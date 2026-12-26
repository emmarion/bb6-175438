From L3 Require lin3e20_zone lin3e223_place lin3e227_upper lin3e38_lvl lin3e38_sz lin3e437_six lin3e554_source lin3e573_order lin3e653_start lin3e657_gap lin3e659_bound lin3e664_prefix lin3e665_align lin3e707_cost lin3e714_train lin3e717_digits lin3e717_lean lin3e717_paid lin3e726_cap lin3e726_digits lin3e93_sweep lin3e9_unit.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e9_unit lin3e20_zone lin3e38_lvl lin3e38_sz lin3e223_place lin3e227_upper lin3e573_order lin3e653_start lin3e665_align lin3e714_train lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt p4 lin3e38_k2.kap2K.
From L3 Require Import lin3e717_digits lin3e657_gap lin3e659_bound lin3e664_prefix lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque wideMarker.
From L3 Require Import lin3e707_cost lin3e717_paid lin3e437_six lin3e554_source lin3e717_lean lin3e726_digits lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque horizonX initialUpper.
From L3 Require Import lin3e726_cap.
Lemma second_old k u j :
 let d:=secondD k in let r:=initialUpper k in
 let x:=valueAt d r u j in let z:=valueAt d r (u-1) j in
 (7<=k)%nat -> (j<u)%nat -> 0<=3*z<=x.
Proof.
 intros d r x z K J.
 pose proof (floor_second k (u-1) j K ltac:(lia)) as Z. fold d r z in Z.
 destruct (second_ready k K) as [V (A & B & _)].
 pose proof (aged_mark d r (u-1) j (proj1 V) ltac:(lia)) as E.
 replace (S (u-1)) with u in E by lia. fold x z in E. fold d in A,B. nia.
Qed.
Theorem second_lean_end k u y :
 let d:=secondD k in let r:=initialUpper k in let h:=wideMarker d r u in
 let P:=(Pnx (upperP k)) in let x:=valueAt d r u h in let D:=tollL P-x in
 let g:=Z.of_N (gapAt d r u h)-4*D-12 in
 (7<=k)%nat -> (horizonX k<=u)%nat -> (y<=limit P)%nat ->
 AP P<x<tollL P ->
 0<=3*D+12<=64*p4 P /\ endBounds P y (Z.to_N g).
Proof.
 intros d r h P x D g K U Y H.
 pose proof (proj1 (usable d r u (proj1 (second_ready k K)))) as B. fold h in B.
 pose proof (Nat.Div0.mul_div_le u 2).
 pose proof (proj1 (second_room k u h K U ltac:(apply Nat.div_le_lower_bound;lia))) as Age.
 unfold clearanceExp in Age.
 pose proof (regPL k 2 ltac:(lia)) as L. change (RegSz P) in L.
 destruct (lean_cost P x _ L H (second_old k u h K ltac:(lia))) as (Positive & T & G).
 split;[exact T|].
 fold d r D in G,Positive. set (z:=valueAt d r (u-1) h) in *.
 assert (E:g=KR P+4-3*z-4*D-12).
 { unfold g,gapAt. change (Z.of_N (Z.to_N (KR P+4-3*z))-4*D-12=KR P+4-3*z-4*D-12).
   rewrite Z2N.id by exact Positive. reflexivity. }
 rewrite E. apply end_form.
 - pose proof (small_cost P y ltac:(pose proof (proj1 L);lia) Y).
   fold D in G. lia.
 - pose proof (second_digit k (u-1) h K ltac:(lia)) as Digit. fold d r z in Digit.
   assert (R:KR P mod 4=0) by (rewrite (KR_R _ L);unfold P,upperP,Pnx;lia).
   lia.
Qed.
