From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e34_tr lin3e41_tow lin3e525_tick lin3e582_child.
Import ListNotations.
Local Open Scope nat_scope.
Inductive repaid : nat -> nat -> Z -> list lev -> nat -> Z -> list lev -> list lev -> Prop :=
| bottom P r z : repaid 0 P r z P r z []
| row_back depth d r rs G g gf z C a w paid :
 let P:=dP d in let x:=lastPaid P r rs in
 readyRow d r rs G g gf ->
 repaid depth (Pnx P) (further P x g gf) z C a w paid ->
 repaid (S depth) P r (lvOf P (rs,G,Some g,Some gf)::z) C a w
   (lvOf P (afterCarry P r rs g)::paid).
