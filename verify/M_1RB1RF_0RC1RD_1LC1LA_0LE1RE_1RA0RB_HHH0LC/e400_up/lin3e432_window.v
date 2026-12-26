From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_loop lin3e224_margin lin3e224_class lin3e221_next lin3e35_kap lin3e83_law.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma margin_cost ka i t j :
 lin3e224_margin.margin ka (i+8*j) (t+2*j) <->
 (4*i+2*t+2*ka+99+36*j<=P0K ka).
Proof.
 unfold lin3e224_margin.margin,smallIndex,lin3e83_law.pK. lia.
Qed.
Theorem window_5124 j :
 window 6 5108 1275 j <-> 2<=j<=230.
Proof.
 unfold window. rewrite margin_cost. assert (H:Z.of_nat (P0K 6)=31399%Z) by (vm_compute;reflexivity).
 assert (L:largeExp 6 5108 1275) by (vm_compute;discriminate).
 rewrite (Nat2Z.inj_le _ (P0K 6)), Nat2Z.inj_add, (Nat2Z.inj_mul 36 j), H.
 change (largeExp 6 5108 1275 /\ 2<=j /\ (23093+36*Z.of_nat j<=31399)%Z <-> 2<=j<=230). clear H. split.
 - intros (_ & A & B). split;[exact A|]. apply Nat2Z.inj_le. change (Z.of_nat j<=230)%Z. lia.
 - intros [A B]. split;[exact L|]. split;[exact A|]. apply Nat2Z.inj_le in B. change (Z.of_nat j<=230)%Z in B. lia.
Qed.
