-- # 一个简单的Lean介绍

-- Lean是一个功能强大的证明助手和编程语言，它结合了函数式编程和形式化证明的特性。
-- 本文将介绍Lean的基本概念和一些简单的例子。

-- See: https://agda-zh.github.io/PLFA-zh/
-- See: https://lean-lang.org/theorem_proving_in_lean4/

-- ## 安装

-- See: https://lean-lang.org/install/
-- 安装vscode、安装插件、用

-- ## 自然数

-- 自然数是一种归纳数据类型

example := 1
example : Nat := 2
def three : Nat := 3
def four := 4

-- 其定义应该类似于下面的代码

inductive MyNat : Type where
    | zero : MyNat
    | succ : MyNat -> MyNat

-- 简单的123的例子

def MyNat.one : MyNat := MyNat.succ MyNat.zero
def MyNat.two : MyNat := MyNat.succ MyNat.one
def MyNat.three : MyNat := MyNat.succ MyNat.two

-- 定义分析

example : Type := MyNat
example : MyNat := MyNat.zero
example : MyNat -> MyNat := MyNat.succ

-- 自然数的运算

-- 加法

def MyNat.add (a : MyNat) (b : MyNat) : MyNat :=
  match a with
  | MyNat.zero => b
  | MyNat.succ m => MyNat.succ (MyNat.add m b)

-- 我们分析一下上面的代码
-- 1. `add`是一个函数，接受两个参数`a`和`b`，它们都是`MyNat`类型。
-- 2. `match a with`是一个模式匹配语句，用于根据`a`的值来决定如何执行函数。
-- 3. 如果`a`是`MyNat.zero`，则返回`b`。
-- 4. 如果`a`是`MyNat.succ m`，则递归调用`add`函数，将`m`和`b`作为参数，并在结果上应用`MyNat.succ`。
-- 5. 最终返回一个`MyNat`类型的结果。
-- 通过这种方式，我们定义了一个自然数的加法函数，对于任意两个自然数`a`和`b`，它都能返回它们的和。

-- 1 + 2 = 3
#eval MyNat.add MyNat.one MyNat.two

-- 乘法

def MyNat.mul (a : MyNat) (b : MyNat) : MyNat :=
  match a with
  | MyNat.zero => MyNat.zero
  | MyNat.succ m => MyNat.add b (mul m b)

-- 2 * 3 = 6
#eval MyNat.mul MyNat.two MyNat.three

-- 柯里化

-- 将接受两个参数的函数转换为接受一个参数的函数，返回另一个接受一个参数的函数，这种技术称为柯里化（Currying）。

-- ## 归纳证明

-- CH同构
-- 命题 <-> 类型
-- 证明 <-> 对象

inductive MyEqualType (a: MyNat) : MyNat -> Type where
  | refl : MyEqualType a a

-- 证明 0 = 0
example : MyEqualType MyNat.zero MyNat.zero := MyEqualType.refl

-- 我们分析一下上面的代码
-- 1. `MyEqualType`是一个依赖类型，它接受一个`MyNat`类型的参数`a`，并返回一个类型，该类型表示两个`a`相等的`MyNat`类型的值。
-- 2. `MyEqualType`的构造函数`refl`表示对于任何`MyNat`类型的值`a`，都有一个`MyEqualType a a`的值，表示`a`和`a`是相等的。
-- 3. 下面的`example`是一个具体的证明，它表明`MyNat.zero`和`MyNat.zero`是相等的，使用了`MyEqualType.refl`构造函数。

-- 虽然命题视为类型，但在Lean中，存在特殊的Universe叫做Prop

inductive MyEqual (a: MyNat) : MyNat -> Prop where
  | refl : MyEqual a a

-- 证明 1 = 1
theorem oneIsOne : MyEqual MyNat.one MyNat.one := MyEqual.refl

-- 结合律

-- 先介绍个两个很甜的语法糖
def MyNat.eight : MyNat := MyNat.mul MyNat.two MyNat.four where
    MyNat.four : MyNat := MyNat.mul MyNat.two MyNat.two

def MyNat.twentySeven : MyNat :=
    let MyNat.nine := MyNat.mul MyNat.three MyNat.three
    MyNat.mul MyNat.three MyNat.nine

-- (a + b) + c = a + (b + c)
theorem addAssoc (a b c : MyNat) : MyEqual (MyNat.add (MyNat.add a b) c) (MyNat.add a (MyNat.add b c)) :=
    match a with
    -- 如果 a = 0，那么要证明的就是
    -- (0 + b) + c = 0 + (b + c)
    -- 根据定义，两边都是 b + c，可以直接使用refl
    | MyNat.zero => MyEqual.refl
    -- (succ m + b) + c = succ m + (b + c)
    -- 我们慢慢考虑
    | MyNat.succ m =>
        -- 上一步我们已经知道
        -- (m + b) + c = m + (b + c)
        let lastResult := addAssoc m b c
        -- x = y 那么 succ x = succ y，这是等价的性质
        let congSucc {x y} (proof: MyEqual x y) : MyEqual (MyNat.succ x) (MyNat.succ y) :=
            match proof with
            | MyEqual.refl => MyEqual.refl
        -- 现在我们可以使用 congSucc 来证明
        -- succ ((m + b) + c) = succ (m + (b + c))
        let lemma1 : MyEqual (MyNat.succ (MyNat.add (MyNat.add m b) c)) (MyNat.succ (MyNat.add m (MyNat.add b c))) := congSucc lastResult
        -- 注意到下面这些结论
        -- succ (m + (b + c)) = succ m + (b + c)
        let lemma2 : MyEqual (MyNat.succ (MyNat.add m (MyNat.add b c))) (MyNat.add (MyNat.succ m) (MyNat.add b c)) := MyEqual.refl
        -- succ (m + b) + c = succ ((m + b) + c)
        let lemma3 : MyEqual (MyNat.add (MyNat.succ (MyNat.add m b)) c) (MyNat.succ (MyNat.add (MyNat.add m b) c)) := MyEqual.refl
        -- (succ m + b) + c = succ (m + b) + c
        let lemma4 : MyEqual (MyNat.add (MyNat.add (MyNat.succ m) b) c) (MyNat.add (MyNat.succ (MyNat.add m b)) c) := MyEqual.refl
        -- 现在可以将这些结论结合起来，x = y, y = z 那么 x = z，这是等价的性质
        let trans {x y z} (proof1: MyEqual x y) (proof2: MyEqual y z) : MyEqual x z :=
            match proof1, proof2 with
            | MyEqual.refl, MyEqual.refl => MyEqual.refl
        trans lemma3 (trans lemma4 (trans lemma1 lemma2))

-- 至此，我们证明了
-- (a + b) + c = a + (b + c)

-- 实际上，这个证明不仅没有利用常用lemma，如trans、cong的性质，也很冗余，不过从这个证明中，我们可以看到Lean的证明过程是如何一步步构建的。

-- a + b = b + a
theorem addComm (a b : MyNat) : MyEqual (MyNat.add a b) (MyNat.add b a) := sorry
-- 交换率不再赘述。（实际上是懒了）

-- ## 否定

inductive Bottom : Prop where
-- 这是一个空类型，表示没有值的类型。
-- 在Lean中，空类型通常用于表示不可能的情况。
-- 通过定义一个空类型，我们可以在证明中使用它来表示某些命题的否定。

def MyNot (p : Prop) : Prop := p -> Bottom

-- 在这里提供几个例子，比如 p -> !! p
theorem introduceDoubleNegation (p : Prop) :
   p
------------------
-> MyNot (MyNot p)
:= fun (h : p) => fun (hNot : p -> Bottom) => hNot h
-- 观察上面的代码，我们可以看到
-- 1. `introduceDoubleNegation`是一个函数，它接受一个命题`p`的证明，并返回一个命题`MyNot (MyNot p)`的证明。
-- 2. 也就是在知道`p`的情况下，我们可以构造`(p -> Bottom) -> Bottom`这个类型的实例。
-- 3. 也就是我们知道`p`和`p -> Bottom`的两个实例/条件，需要构造一个`Bottom`类型的实例，这很简单，直接调用即可。

axiom eliminationDoubleNegation (p : Prop) :
   MyNot (MyNot p)
------------------
-> p

-- 这个在直觉逻辑下无法证明，这是区分直觉逻辑和经典逻辑的地方。

-- 不过我们可以 !!!p -> !p

theorem eliminationTripleNegation (p : Prop) :
   MyNot (MyNot (MyNot p))
--------------------------
-> MyNot p :=
    fun (hNotNot : MyNot (MyNot (MyNot p))) =>
    fun (h : p) =>
    hNotNot (fun (hNot : MyNot p) => hNot h)
-- 好了。

-- ## 且或

inductive MyAnd (a b : Prop) : Prop where
    | intro : a -> b -> MyAnd a b

inductive MyOr (a b : Prop) : Prop where
    | left : a -> MyOr a b
    | right : b -> MyOr a b

-- ## 背景

-- 直觉类型理论
-- 0 type (bottom type)
-- 1 type (top type)
-- 2 type (boolean type)

-- sigma type (dependent pair)
-- pi type (dependent function)
-- equal type
-- inductive types
-- universe types
