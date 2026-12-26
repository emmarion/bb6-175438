From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3s7_blk lin3e22_climb lin3e35_wok lin3e35_mwin lin3e37_winc lin3e38_win lin3e15_cross lin3e40_w3 lin3e40_w4.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition ti5 := [lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pC].
Definition u5 (k:nat) := pD :: pD :: pD :: lin3k_phi.pA :: pC :: pD :: pD :: rep pC ti5 k.
Lemma u5_len k : length (u5 k ++ [lin3k_phi.pA;pD;pB]) = (k+14)%nat.
Proof. unfold u5. cbn [app]. rewrite rep_app. cbn [length]. rewrite rep_len. cbn [length ti5 app]. lia. Qed.
Lemma u5_NF k : NF (u5 k ++ [lin3k_phi.pA;pD;pB]).
Proof. unfold u5. cbn [app]. rewrite rep_app. repeat constructor. apply rep_NF;repeat constructor. Qed.
Lemma u5_Tv k : 3 * Tv (u5 k ++ [lin3k_phi.pA;pD;pB]) = 40960000 * p4 k + 129368.
Proof.
 unfold u5. cbn [app]. rewrite rep_app. unfold ti5. cbn [app]. cbn [Tv length tdg]. rewrite rep_len. cbn [length].
 pose proof (rep_Tv pC [lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pC;lin3k_phi.pA;pD;pB] k) as T. cbn [Tv tdg length] in T. rewrite (pw k 7) in T.
 replace (S (S (S (S (k+7))))) with (S (k+10)) by lia.
 replace (S (S (S (k+7)))) with (S (k+9)) by lia.
 rewrite (pw k 7), (pw k 9), (pw k 10).
 change (p4 10) with 1048576 in *.
 change (p4 9) with 262144 in *.
 change (p4 8) with 65536 in *.
 change (p4 7) with 16384 in *.
 change (p4 6) with 4096 in *.
 change (p4 5) with 1024 in *.
 change (p4 4) with 256 in *.
 change (p4 3) with 64 in *.
 change (p4 2) with 16 in *.
 change (p4 1) with 4 in *.
 lia.
Qed.
Lemma u5_ok3 k : exists l s, okGS (u5 k ++ [lin3k_phi.pA;pDp;pB]) = Some (l,s) /\ 3*LpN (k+13)<=s.
Proof.
 destruct (okGS_repC [lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pC;lin3k_phi.pA;pDp;pB] 21845 186 eq_refl k) as (s & E & Hs).
 unfold u5. cbn [app]. rewrite rep_app. unfold ti5. cbn [app].
 pose proof (okGS_D _ _ _ (okGS_D _ _ _ (okGS_D _ _ _ (okGS_A _ _ _ (okGS_C _ _ _ (okGS_D _ _ _ (okGS_D _ _ _ E))) ltac:(lia))))) as F. eexists _,_. split;[exact F|].
 rewrite rep_len. cbn [length]. replace (k+13)%nat with (S (S (S (S (S (S (k+7))))))) by lia.
 rewrite !LpN_S. lia.
Qed.
Lemma u5_ok4 k : exists l s, okGS (u5 k ++ [pB;lin3k_phi.pA;pB;pB]) = Some (l,s) /\ 3*LpN (k+13)<=s.
Proof.
 destruct (okGS_repC [lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pC;pB;lin3k_phi.pA;pB;pB] 87381 766 eq_refl k) as (s & E & Hs).
 unfold u5. cbn [app]. rewrite rep_app. unfold ti5. cbn [app].
 pose proof (okGS_D _ _ _ (okGS_D _ _ _ (okGS_D _ _ _ (okGS_A _ _ _ (okGS_C _ _ _ (okGS_D _ _ _ (okGS_D _ _ _ E))) ltac:(lia))))) as F. eexists _,_. split;[exact F|].
 rewrite rep_len. cbn [length]. replace (k+13)%nat with (S (S (S (S (S (k+8)))))) by lia.
 rewrite !LpN_S. lia.
Qed.
Definition tm5 := [lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pC;pB;lin3k_phi.pA;lin3k_phi.pA;pC].
Definition xm5 (k:nat) := pD :: pD :: pD :: lin3k_phi.pA :: pC :: pD :: pD :: rep pC tm5 k.
Lemma xm5_len k : length (xm5 k) = (k+15)%nat.
Proof. unfold xm5. cbn [length]. rewrite rep_len. cbn [length tm5 app]. lia. Qed.
Lemma xm5_NF k : NF (xm5 k).
Proof. unfold xm5. repeat constructor. apply rep_NF;repeat constructor. Qed.
Lemma xm5_Tv k : 3 * Tv (xm5 k) = 163840000 * p4 k + 517340.
Proof.
 unfold xm5. unfold tm5. cbn [app]. cbn [Tv length tdg]. rewrite rep_len. cbn [length].
 pose proof (rep_Tv pC [lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pC;pB;lin3k_phi.pA;lin3k_phi.pA;pC] k) as T. cbn [Tv tdg length] in T. rewrite (pw k 8) in T.
 replace (S (S (S (S (k+8))))) with (S (k+11)) by lia.
 replace (S (S (S (k+8)))) with (S (k+10)) by lia.
 rewrite (pw k 8), (pw k 10), (pw k 11).
 change (p4 11) with 4194304 in *.
 change (p4 10) with 1048576 in *.
 change (p4 9) with 262144 in *.
 change (p4 8) with 65536 in *.
 change (p4 7) with 16384 in *.
 change (p4 6) with 4096 in *.
 change (p4 5) with 1024 in *.
 change (p4 4) with 256 in *.
 change (p4 3) with 64 in *.
 change (p4 2) with 16 in *.
 change (p4 1) with 4 in *.
 lia.
Qed.
Lemma xm5_ok k : okb (xm5 k)=true.
Proof.
 destruct (okS_repC [lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pC;pB;lin3k_phi.pA;lin3k_phi.pA;pC] 87381 763 eq_refl k) as (s & E & Hs).
 unfold xm5. unfold tm5. cbn [app].
 exact (okS_okb _ _ _ (okS_D _ _ _ (okS_D _ _ _ (okS_D _ _ _ (okS_A _ _ _ (okS_C _ _ _ (okS_D _ _ _ (okS_D _ _ _ E))) ltac:(lia)))))).
Qed.
Definition ts5 := [lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pC;pB;lin3k_phi.pA;lin3k_phi.pA;pC;pD].
Definition shift5 (k:nat) := pD :: pD :: lin3k_phi.pA :: pC :: pD :: pD :: rep pC ts5 k.
Lemma shift5_len k : length (shift5 k) = (k+15)%nat.
Proof. unfold shift5. cbn [length]. rewrite rep_len. cbn [length ts5 app]. lia. Qed.
Lemma shift5_NF k : NF (shift5 k).
Proof. unfold shift5. repeat constructor. apply rep_NF;repeat constructor. Qed.
Lemma shift5_Tv k : 3 * Tv (shift5 k) = 655360000 * p4 k + 2069360.
Proof.
 unfold shift5. unfold ts5. cbn [app]. cbn [Tv length tdg]. rewrite rep_len. cbn [length].
 pose proof (rep_Tv pC [lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pC;pB;lin3k_phi.pA;lin3k_phi.pA;pC;pD] k) as T. cbn [Tv tdg length] in T. rewrite (pw k 9) in T.
 replace (S (S (S (S (k+9))))) with (S (k+12)) by lia.
 replace (S (S (S (k+9)))) with (S (k+11)) by lia.
 rewrite (pw k 9), (pw k 11), (pw k 12).
 change (p4 12) with 16777216 in *.
 change (p4 11) with 4194304 in *.
 change (p4 10) with 1048576 in *.
 change (p4 9) with 262144 in *.
 change (p4 8) with 65536 in *.
 change (p4 7) with 16384 in *.
 change (p4 6) with 4096 in *.
 change (p4 5) with 1024 in *.
 change (p4 4) with 256 in *.
 change (p4 3) with 64 in *.
 change (p4 2) with 16 in *.
 change (p4 1) with 4 in *.
 lia.
Qed.
Lemma shift5_ok k : okb (shift5 k)=true.
Proof.
 destruct (okS_repC [lin3k_phi.pA;lin3k_phi.pA;lin3k_phi.pA;pC;pB;lin3k_phi.pA;lin3k_phi.pA;pC;pD] 349525 3078 eq_refl k) as (s & E & Hs).
 unfold shift5. unfold ts5. cbn [app].
 exact (okS_okb _ _ _ (okS_D _ _ _ (okS_D _ _ _ (okS_A _ _ _ (okS_C _ _ _ (okS_D _ _ _ (okS_D _ _ _ E))) ltac:(lia))))).
Qed.
