From L3 Require lin3e20_zone lin3e39_inst lin3e40_w4 lin3e514_deficit lin3e537_test lin3e538_tests lin3e567_class lin3e567_ready lin3e567_size lin3e9_inv.
From Coq Require Import Arith Lia NArith ZArith.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e9_inv lin3e20_zone.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e514_deficit.
Local Open Scope Z_scope.
Local Opaque lin3e522_turn.stretched.
Local Open Scope Z_scope.
Local Opaque lin3e522_origin.highAge lin3e229_hit.hitY.
From Coq Require Import Znumtheory.
From L3 Require Import lin3e39_inst lin3e40_w4.
Local Open Scope Z_scope.
Local Opaque lin3e252_amount.budget4 lin3e252_range.lift4 lam3 kap3K lin3e252_poly.weight4 lamT kapT.
From L3 Require Import lin3e567_class lin3e567_size lin3e538_tests lin3e537_test lin3e567_ready.
Local Open Scope Z_scope.
Theorem diagonal_tests k a b j :
 let d:=(2+2*a)%nat in let v:=diagonalAge k a b j in
 (60<=k)%nat -> (8<=d /\ b<=d /\ 4*j<=d)%nat ->
 lo4K k<=v<=M4K k -> fourthTests k v.
Proof.
 intros d v K J B.
 set (P:=Pnx (upstairs k)).
 assert (H:(4<=P)%nat) by (unfold P,Pnx;lia).
 destruct (le_dec (k+10) (41+16*a)) as [L|L].
 - exact (next_tests P (k+9) (c4h k) (lamT 2) (kapT k 2) _ _ _ v H
     (lvg4_K k ltac:(lia)) B (fourth_late k a b j K L)).
 - set (h:=(k+walkWidth d b j-1)%nat).
   exact (next_tests P h (v mod mZ h) (lamT 2) (kapT k 2) _ _ _ v H
     (walk_ready k a b j J K ltac:(unfold localSpan;lia)) B eq_refl).
Qed.
