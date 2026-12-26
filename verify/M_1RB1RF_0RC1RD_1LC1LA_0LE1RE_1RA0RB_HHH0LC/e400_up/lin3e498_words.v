From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3b1_jump lin3s7_blk lin3r20_jumpc lin3e12_unit2 lin3e22_climb lin3e35_wok lin3e35_mwin lin3e37_winc.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e38_win.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition uL2 (k : nat) : list ps := pD :: pD :: lin3k_phi.pA :: rep pC [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC] k.
Definition wxL2 (k : nat) : list ps := pD :: pD :: lin3k_phi.pA :: rep pC [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pB; pD; pD; pC] k.
Definition w4L2 (k : nat) : list ps := pD :: lin3k_phi.pA :: rep pC [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pB; pD; pD; pC; pD] k.
Section Words.
Variable k : nat.
Let v := p4 k.
Lemma wNF_u : wNF (uL2 k) = pD :: pD :: lin3k_phi.pA :: rep pC [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pB; pD; pD] k.
Proof. unfold wNF, uL2. cbn [app]. rewrite rep_app. reflexivity. Qed.
Lemma wIn_u : wIn (uL2 k) = pD :: pD :: lin3k_phi.pA :: rep pC [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pB; pD; pDp] k.
Proof. unfold wIn, uL2. cbn [app]. rewrite rep_app. reflexivity. Qed.
Lemma wOut_u : wOut (uL2 k) = pD :: pD :: lin3k_phi.pA :: rep pC [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC; pB; pB; pDp] k.
Proof. unfold wOut, uL2. cbn [app]. rewrite rep_app. reflexivity. Qed.
Lemma wNF_len : length (wNF (uL2 k)) = (k + 50)%nat.
Proof. rewrite wNF_u. cbn [length]. rewrite rep_len. cbn [length]. lia. Qed.
Lemma wNF_NFu : NF (wNF (uL2 k)).
Proof. rewrite wNF_u. repeat constructor. apply rep_NF; repeat constructor. Qed.
Lemma wNF_Tv : 3 * Tv (wNF (uL2 k)) = 792281625142643375935439503360*v + 123475272527927852662700114048.
Proof.
 rewrite wNF_u. cbn [Tv length tdg]. rewrite rep_len.
 pose proof (rep_Tv pC [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pB; pD; pD] k) as T.
 change (3*Tv (rep pC [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pB; pD; pD] k)+79228162514264337593543950336=202703435042192190256244064384+p4 (S (k+47))) in T.
 change (length [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pB; pD; pD]) with 47%nat.
 rewrite (pw k 47) in *. change (p4 47) with 19807040628566084398385987584 in *. fold v in T |- *. lia.
Qed.
Lemma wIn_ok : exists l s, okS (wIn (uL2 k)) = Some (l, s) /\ 3 * LpN (k + 49) <= s.
Proof.
  destruct (okS_repC [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pB; pD; pDp] 26409387504754779197847983445 3886783611177869169376420692 eq_refl k) as (s & E & Hs). rewrite wIn_u.
  pose proof (okS_D _ _ _ (okS_D _ _ _ (okS_A _ _ _ E ltac:(lia)))) as E3. eexists _, _. split; [exact E3|].
  rewrite rep_len. cbn [length]. replace (k + 49)%nat with (S (S (k + 47))) by lia. rewrite !LpN_S. lia.
Qed.
Lemma wOut_ok : exists l s, okS (wOut (uL2 k)) = Some (l, s) /\ 3 * LpN (k + 49) <= s.
Proof.
  destruct (okS_repC [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC; pB; pB; pDp] 105637550019019116791391933781 15547134444711476677505682931 eq_refl k) as (s & E & Hs). rewrite wOut_u.
  pose proof (okS_D _ _ _ (okS_D _ _ _ (okS_A _ _ _ E ltac:(lia)))) as E3. eexists _, _. split; [exact E3|].
  rewrite rep_len. cbn [length]. replace (k + 49)%nat with (S (S (k + 47))) by lia. rewrite !LpN_S.
  replace (k + 48)%nat with (S (k + 47)) by lia. rewrite LpN_S. pose proof (LpN_pos (k + 47)). lia.
Qed.
Lemma wx_len : length (wxL2 k) = (k + 51)%nat.
Proof. unfold wxL2. cbn [length]. rewrite rep_len. cbn [length]. lia. Qed.
Lemma w4_len : length (w4L2 k) = (k + 51)%nat.
Proof. unfold w4L2. cbn [length]. rewrite rep_len. cbn [length]. lia. Qed.
Lemma wx_NF : NF (wxL2 k). Proof. unfold wxL2. repeat constructor. apply rep_NF; repeat constructor. Qed.
Lemma w4_NF : NF (w4L2 k). Proof. unfold w4L2. repeat constructor. apply rep_NF; repeat constructor. Qed.
Lemma wx_Tv : 3 * Tv (wxL2 k) = 3169126500570573503741758013440*v + 493901090111711410650800456204.
Proof.
 unfold wxL2. cbn [Tv length tdg]. rewrite rep_len.
 pose proof (rep_Tv pC [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pB; pD; pD; pC] k) as T.
 change (3*Tv (rep pC [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pB; pD; pD; pC] k)+316912650057057350374175801344=810813740168768761024976257548+p4 (S (k+48))) in T.
 change (length [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pB; pD; pD; pC]) with 48%nat.
 rewrite (pw k 48) in *. change (p4 48) with 79228162514264337593543950336 in *. fold v in T |- *. lia.
Qed.
Lemma w4_Tv : 3 * Tv (w4L2 k) = 12676506002282294014967032053760*v + 1975604360446845642603201824816.
Proof.
 unfold w4L2. cbn [Tv length tdg]. rewrite rep_len.
 pose proof (rep_Tv pC [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pB; pD; pD; pC; pD] k) as T.
 change (3*Tv (rep pC [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pB; pD; pD; pC; pD] k)+1267650600228229401496703205376=3243254960675075044099905030192+p4 (S (k+49))) in T.
 change (length [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pB; pD; pD; pC; pD]) with 49%nat.
 rewrite (pw k 49) in *. change (p4 49) with 316912650057057350374175801344 in *. fold v in T |- *. lia.
Qed.
Lemma wx_ok : okb (wxL2 k) = true.
Proof.
  destruct (okS_repC [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pB; pD; pD; pC] 105637550019019116791391933781 15547134444711476677505682897 eq_refl k) as (s & E & Hs). unfold wxL2.
  exact (okS_okb _ _ _ (okS_D _ _ _ (okS_D _ _ _ (okS_A _ _ _ E ltac:(lia))))).
Qed.
Lemma w4_ok : okb (w4L2 k) = true.
Proof.
  destruct (okS_repC [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pB; pD; pD; pC; pD] 422550200076076467165567735125 62188537778845906710022731724 eq_refl k) as (s & E & Hs). unfold w4L2.
  exact (okS_okb _ _ _ (okS_D _ _ _ (okS_A _ _ _ E ltac:(lia)))).
Qed.
End Words.
