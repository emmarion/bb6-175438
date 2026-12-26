From L3 Require lin3e15_cross lin3e15_ucls lin3e28_merge lin3e35_kap lin3e38_lvl lin3e41_tow lin3e503_direct lin3e550_first lin3e568_cut lin3e573_order lin3e580_sound lin3e584_plan lin3e584_row lin3e585_guard lin3e585_marks lin3e587_inside lin3e588_cost lin3e591_adjust lin3e591_land lin3e591_merge lin3e9_inv.
From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e9_inv lin3e41_tow lin3e573_order lin3e15_ucls lin3e503_direct lin3e38_lvl lin3e35_kap lin3e568_cut lin3e550_first lin3e584_row lin3e584_plan lin3e580_sound lin3e585_marks lin3e585_guard lin3e587_inside lin3e588_cost.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e39_inst.cT PL mZ P0K.
From L3 Require Import lin3e591_adjust lin3e15_cross lin3e28_merge lin3e591_land lin3e591_merge lin3e580_sound.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition roomAt k h := 2*S h<=P0K k /\ h<PL k 2.
Definition markCert k z u j :=
 let P:=dP (profile k z) in let X:=corrected k z u j in
 exists h, roomAt k h /\ WokG X (rowClass z) P h 3=true /\
 (j=u/2 -> mwin false P h h (mergeCode X h)=true).
Definition childCert k z u :=
 let P:=dP (profile k z) in
 exists a h t, roomAt k h /\
 allGate (2*S P+2) a h t (Z.to_N (correctedHit k z u mod mZ h))=true.
Definition localCert k z n :=
 (forall u,u<n -> forall j,j<=u/2 -> ~readyDigits k (rowIndex z) (u-j) ->
   markCert k z u j) /\
 (forall l,5+4*l<=n -> ~feeReady k (rowIndex z) l -> childCert k z (1+4*l)).
Lemma one_mark k x y z u j :
 let d:=profile k z in let v:=valueAt d (amount k z) u j in
 60<=k -> firstPrice k x -> firstThird k x y -> z<=k -> ready k z ->
 j<=u/2 -> (dlo d<=v<=dM d)%Z -> markCert k z u j ->
 LandG (dcl d) (dP d) (Z.to_N v) /\
 (j=u/2 -> merge_test (dP d) (dD0 d) v).
Proof.
 intros d v K X Y Z0 [_ [A L]] J B (h & [H W] & F & M).
 assert (U:j<=u) by (pose proof (Nat.Div0.mul_div_le u 2);lia).
 pose proof (plain_marker k x y z u j h K X Y H W Z0 L U) as E.
 pose proof (proj1 (proj2 (profile_ok k z K Z0))) as R.
 pose proof (corrected_land (dP d) (rowClass z) h (corrected k z u j) v
    R (profile_class z) B (marker_mod4 k z u j K Z0 A U) E F) as T.
 split;[exact T|intro Q].
 exact (corrected_merge k z h (corrected k z u j) v K Z0 W B T E (M Q)).
Qed.
Lemma cert_left k x y I z n :
 60<=k -> firstPrice k x -> firstThird k x y -> ready k z -> billFor k I z n ->
 localCert k z n -> forall u,u<n -> leftTests k z u.
Proof.
 intros K X Y A [Z0 [_ Q]] [F _] u U.
 pose proof (proj1 (profile_ok k z K Z0)) as D.
 pose proof (proj1 (cost_exact k z n K Z0 (proj2 (proj2 A))) Q) as B.
 pose proof (fun j (J:j<=u/2) G=>one_mark k x y z u j K X Y Z0 A J
  (mark_in_range _ _ (n-1) u j D (proj1 (proj1 A)) B ltac:(lia) J) (F u U j J G)) as T.
 split;[intros j J G;exact (proj1 (T j J G))|intro G;exact (proj2 (T _ (le_n _) G) eq_refl)].
Qed.
