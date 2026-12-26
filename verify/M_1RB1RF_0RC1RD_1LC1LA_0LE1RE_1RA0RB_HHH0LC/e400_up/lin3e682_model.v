From L3 Require lin3e224_class lin3e27_geo lin3e302_pure lin3e38_lvl lin3e39_inst lin3e530_ledger lin3e555_order lin3e653_find lin3e83_law.
From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e27_geo lin3e38_lvl lin3e39_inst lin3e83_law lin3e224_class lin3e302_pure lin3e530_ledger lin3e555_order lin3e653_find.
Local Open Scope nat_scope.
Local Opaque PL lin3e35_kap.PK lin3e35_kap.P0K Yq Bq magnify muL lamT kapT passAt factor gainAt.
Definition boundP P := ((4^Z.of_nat P-(12*Z.of_nat P+16))/4)%Z.
Definition fits k i r u j := (passAt (lamT i) (kapT k i) r u j <=? boundP (PL k (S i)))%Z.
Definition dueAge k i r := boundary_at (fun u=>fits k i r u (u/2)).
Definition point k i r u :=
 (i,u,boundary_at (fits k i r u) (u/2),4^i*(u+4)-(if i <? 5 then 0 else 512)-5).
Definition firstCash k :=
 let V:=(magnify k*(17*Yq k 20 5*(5*Bq k-1)))%Z in
 ((factor (PL k 1) lam2*(muL lam2*(lam2^2*V))-kapT k 1)/(lamT 1-1))%Z.
Definition phase i := if i =? 4 then 3 else 5.
Definition liftCash k i r :=
 let l:=lamT i in let h:=phase i in
 ((factor (PL k (S i)) l*(gainAt l (h-1) (h/2-1)*vL l (kapT k i) r)-kapT k (S i))/(lamT (S i)-1))%Z.
Fixpoint choose k b i r m last {struct b} :=
 match b with 0=>last | S a=>
 let u:=dueAge k i r m in let s:=if u <? m then point k i r u else last in
 choose k a (S i) (liftCash k i r) ((u-phase i-4)/4) s end.
Definition allowance1 k := if k =? 7 then 893 else 256*(4^(k-8)*14)-131.
Definition cutoff k :=
 let r:=firstCash k in let x:=dueAge k 1 r (allowance1 k) in
 choose k (2+(k-7)) 2 (liftCash k 1 r) ((x-9)/4) (point k 1 r x).
