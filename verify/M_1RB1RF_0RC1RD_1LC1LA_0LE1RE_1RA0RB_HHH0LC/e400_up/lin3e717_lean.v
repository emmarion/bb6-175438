From L3 Require lin3e20_zone lin3e223_place lin3e227_upper lin3e257_measured lin3e38_lvl lin3e38_sz lin3e504_hist lin3e573_order lin3e657_gap lin3e659_bound lin3e664_prefix lin3e665_align lin3e669_origin lin3e671_law lin3e707_cost lin3e714_train lin3e715_saved lin3e717_cap lin3e717_digits lin3e717_paid lin3e93_sweep lin3e9_unit.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e9_unit lin3e20_zone lin3e38_lvl lin3e38_sz lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist lin3e573_order lin3e665_align lin3e669_origin lin3e671_law lin3e714_train lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt p4 lin3e38_k2.kap2K.
From L3 Require Import lin3e717_digits lin3e657_gap lin3e659_bound lin3e664_prefix lin3e715_saved lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque wideMarker.
From L3 Require Import lin3e717_cap lin3e707_cost lin3e717_paid lin3e93_sweep.
Local Open Scope Z_scope.
Lemma lean_cost P x z :
 RegSz P -> AP P<x<tollL P -> 0<=3*z<=x ->
 let D:=tollL P-x in let g:=KR P+4-3*z in
 0<=g /\ 0<=3*D+12<=64*p4 P /\ p4 P<=g-4*D-12<=64*p4 P.
Proof.
 intros A H V D g. unfold g,D,tollL in *. rewrite (AP_R _ A),(UK_R _ A) in H.
 rewrite (KR_R _ A),(UK_R _ A),p4_eq.
 pose proof (L_A _ A). pose proof (n_A _ A). pose proof (A_big _ A). lia.
Qed.
Lemma lean_old k u j :
 let d:=lowD k 3 in let r:=due k 0%nat in
 let x:=valueAt d r u j in let z:=valueAt d r (u-1) j in
 (7<=k)%nat -> (j<u)%nat -> 0<=3*z<=x.
Proof.
 intros d r x z K J.
 pose proof (floor_root k (u-1) j K ltac:(lia)) as Z. fold d r z in Z.
 destruct (bottom_ready k K) as [V (A & B & _)].
 pose proof (aged_mark d r (u-1) j (proj1 V) ltac:(lia)) as E.
 replace (S (u-1)) with u in E by lia. fold x z in E. fold d in A,B. nia.
Qed.
Theorem lean_end_bounds k u y :
 let d:=lowD k 3 in let r:=due k 0%nat in let h:=wideMarker d r u in
 let P:=upperP k in let x:=valueAt d r u h in let D:=tollL P-x in
 let g:=Z.of_N (gapAt d r u h)-4*D-12 in
 (7<=k)%nat -> (rootDate k<=u)%nat -> (y<=limit P)%nat ->
 AP P<x<tollL P ->
 0<=3*D+12<=64*p4 P /\ endBounds P y (Z.to_N g).
Proof.
 intros d r h P x D g K U Y H.
 pose proof (proj1 (usable d r u (proj1 (bottom_ready k K)))) as B. fold h in B.
 pose proof (Nat.Div0.mul_div_le u 2).
 pose proof (proj1 (room_digits k u h K U ltac:(apply Nat.div_le_lower_bound;lia))) as Age.
 unfold clearanceExp in Age.
 pose proof (regPL k 1 ltac:(lia)) as L. change (RegSz P) in L.
 destruct (lean_cost P x _ L H (lean_old k u h K ltac:(lia))) as (Positive & T & G).
 split;[exact T|].
 fold d r D in G,Positive. set (z:=valueAt d r (u-1) h) in *.
 assert (E:g=KR P+4-3*z-4*D-12).
 { unfold g,gapAt. change (Z.of_N (Z.to_N (KR P+4-3*z))-4*D-12=KR P+4-3*z-4*D-12).
   rewrite Z2N.id by exact Positive. reflexivity. }
 rewrite E. apply end_form.
 - pose proof (small_cost P y ltac:(pose proof (proj1 L);lia) Y).
   fold D in G. lia.
 - pose proof (marker_digit k (u-1) h K ltac:(lia)) as Digit. fold d r z in Digit.
   assert (R:KR P mod 4=0) by (rewrite (KR_R _ L);unfold P,upperP,Pnx;lia).
   lia.
Qed.
