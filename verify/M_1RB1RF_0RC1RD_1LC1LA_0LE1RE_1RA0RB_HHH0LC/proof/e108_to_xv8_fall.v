(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import b2_to_s3_walk c3_to_d16_seeds c4_to_e30_gen d0_to_e18_cycle d18_to_d26_hand d25_to_e24_law_p1 d25_to_s5_absorb e12_to_e12_place
 e15_to_e17_bval e35_to_e702_origin e9_to_e16_pi r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e108_end.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_comp lin3d27_death lin3d44_partial lin3s7_blk lin3e9_unit lin3e9_inv lin3e12_place
 lin3e24_end lin3e24_law lin3e24_coord lin3d18_frame lin3r20_round lin3r20_jumpc lin3e35_kap lin3e35_cst Znumtheory.
Local Open Scope Z_scope.
Definition UKg (n : nat) : Z := Uout n + Kd n.
Lemma UKg_C n : UKg n = lin3d25_window.UoN n + lin3s6_kd.KdC n.
Proof. unfold UKg. rewrite lin3d25_window.UoN_eq, lin3s6_kd.KdC_eq, lin3m2_rcfg.KdF_eq. reflexivity. Qed.
Theorem UKg_gen n : (1 <= n)%nat -> UKg n = 8 * Z.of_N (LpN n) - 2 * Z.of_nat n - 2 - Z.of_N (lin3e9_inv.kap n).
Proof. intro Hn. pose proof (kap_kapG n) as E. rewrite UKg_C, (UoN_gen n Hn), (KdC_gen n Hn). lia. Qed.
Theorem KR_UKg n : (1 <= n)%nat -> KR n = 3 * UKg n + 8.
Proof. intro Hn. rewrite (KR_KU n Hn), (KU_closed n Hn), (UKg_gen n Hn). lia. Qed.
Theorem AP_UKg n : (1 <= n)%nat -> UKg n - AP n = 2 * Z.of_N (LpN n) + 6.
Proof. intro Hn. rewrite (AP_closed n Hn), (UKg_gen n Hn). lia. Qed.
Lemma UKg_S n : (1 <= n)%nat -> UKg n <= UKg (S n).
Proof.
  intro Hn. rewrite (UKg_gen n Hn), (UKg_gen (S n) ltac:(lia)), LpN_S. pose proof (kap_kapG (S n)) as E.
  pose proof (kapG_le 3 (S n)) as H1. pose proof (LpN_lin n) as H2. lia.
Qed.
Lemma UKg_le K : (1 <= K)%nat -> forall i, UKg K <= UKg (K + i).
Proof.
  intro HK. induction i as [|i IH]; [rewrite Nat.add_0_r; lia|].
  replace (K + S i)%nat with (S (K + i)) by lia. pose proof (UKg_S (K + i) ltac:(lia)). lia.
Qed.
Lemma LpN_diff K : forall j, exists q, Z.of_N (LpN (K + j)) - Z.of_N (LpN K) = q * 4 ^ Z.of_nat (S K).
Proof.
  induction j as [|j [q IH]]; [exists 0; rewrite Nat.add_0_r; lia|].
  replace (K + S j)%nat with (S (K + j)) by lia. rewrite LpN_S.
  pose proof (pow4_Lp (K + j)) as E. apply (f_equal Z.of_N) in E. rewrite N2Z.inj_pow, nat_N_Z in E. change (Z.of_N 4) with 4 in E.
  replace (Z.of_nat (S (K + j))) with (Z.of_nat (S K) + Z.of_nat j) in E by lia. rewrite Z.pow_add_r in E by lia.
  exists (q + 4 ^ Z.of_nat j). lia.
Qed.
Lemma Wok_down P K h c c' : Wok P h c = true -> (h <= K)%nat -> (K <= P)%nat -> c' mod 4 = 1 ->
  (AP K - (c' - 1)) mod mZ h = (AP P - (c - 1)) mod mZ h -> Wok K h c' = true.
Proof.
  unfold Wok. cbv zeta. intros H HhK HKP Hc' E.
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H H2]. apply andb_prop in H as [H H1]. apply andb_prop in H as [H H0].
  apply Z.eqb_eq in H1. rewrite Hc'. rewrite H1 in H2, H3. rewrite E.
  rewrite H, H2. rewrite (proj2 (Nat.leb_le h K) HhK). cbn [andb]. change (1 =? 1) with true. cbn [andb].
  set (om := lowW (Z.to_N ((AP P - (c - 1)) mod mZ h)) h) in *.
  destruct (lastP om); try discriminate;
    (destruct (okS om) as [[l1 s1]|]; [|discriminate]);
    (destruct (okS (removelast om ++ _)) as [[l2 s2]|]; [|discriminate]);
    apply andb_prop in H3; destruct H3 as [A B]; apply N.leb_le in A, B;
    apply andb_true_intro; split; apply N.leb_le; (clear - A HKP B;lia).
Qed.
Theorem land_down P K h c (rho : Z) : (1 <= K)%nat -> Wok P h c = true -> (h <= K)%nat -> (K <= P)%nat ->
  rho mod mZ h = c -> RangeZ K (rho - UKg P + UKg K) -> LandP K (Z.to_N (rho - UKg P + UKg K)).
Proof.
  intros HK HW HhK HKP Hres HR.
  set (rK := rho - UKg P + UKg K) in *.
  assert (HrK : 0 <= rK) by (destruct HR as [Hlo _]; lia).
  assert (Hc4 : c mod 4 = 1).
  { unfold Wok in HW. cbv zeta in HW. apply andb_prop in HW as [HW _]. apply andb_prop in HW as [HW _].
    apply andb_prop in HW as [_ HW]. apply Z.eqb_eq in HW. exact HW. }
  destruct (Uout_mod4 P) as [u1 E1]. destruct (Kd_mod4 P) as [k1 F1]. destruct (Uout_mod4 K) as [u2 E2]. destruct (Kd_mod4 K) as [k2 F2].
  assert (Hr4 : rK mod 4 = 1).
  { unfold rK, UKg. rewrite E1, F1, E2, F2. replace (rho - (4 * u1 + 4 * k1) + (4 * u2 + 4 * k2)) with (rho + (u2 + k2 - u1 - k1) * 4) by lia.
    rewrite Z.mod_add by lia. rewrite <- (mod_mZ_4 h), Hres. exact Hc4. }
  apply (Wok_land K h (rK mod mZ h) (Z.to_N rK)).
  - apply (Wok_down P K h c (rK mod mZ h) HW HhK HKP).
    + rewrite mod_mZ_4. exact Hr4.
    + assert (HPK : (1 <= P)%nat) by lia.
      pose proof (AP_UKg K HK) as A1. pose proof (AP_UKg P HPK) as A2.
      destruct (LpN_diff K (P - K)) as [q Eq]. replace (K + (P - K))%nat with P in Eq by (clear - HKP;lia).
      assert (Ed : exists q', 4 ^ Z.of_nat (S K) = q' * mZ h).
      { exists (4 ^ Z.of_nat (K - h)). unfold mZ. rewrite <- Z.pow_add_r by lia. f_equal. lia. }
      destruct Ed as [q' Eq'].
      assert (X : forall a b, (a - (b mod mZ h - 1)) mod mZ h = (a - (b - 1)) mod mZ h).
      { intros a b. rewrite (Z.mod_eq b (mZ h)) by lia.
        replace (a - (b - mZ h * (b / mZ h) - 1)) with (a - (b - 1) + (b / mZ h) * mZ h) by lia. apply Z.mod_add. lia. }
      rewrite X, <- Hres, X.
      replace (AP K - (rK - 1)) with (AP P - (rho - 1) + (2 * q * q') * mZ h) by (unfold rK; lia).
      apply Z.mod_add. lia.
  - rewrite Z2N.id by exact HrK. reflexivity.
  - rewrite Z2N.id by exact HrK. exact HR.
Qed.
Lemma UO_fresh Q : UO Q t1 (N.to_nat (freshN Q)) = Uout Q.
Proof. unfold freshN, Uout, fresh. rewrite Nat2N.id. reflexivity. Qed.
Lemma fresh_gap Q (G : N) (d : Z) : (1 <= Q)%nat -> Z.of_N G = UKg (S Q) - d -> d <= UKg Q ->
  (bOf (S Q) (freshN (S Q)) <= G)%N /\ Z.of_N (G - bOf (S Q) (freshN (S Q))) = UKg Q - d.
Proof.
  intros HQ HG Hd. pose proof (bOf_UO Q (freshN (S Q)) HQ (fresh_le (S Q))) as E. rewrite UO_fresh in E.
  pose proof (Kd_S Q HQ) as EK. unfold UKg in *. lia.
Qed.
(* one crossing of a gap H from any landed state (s, n) at the marker K, as a one-gap Crosses *)
Lemma crosses_one K s n G H s' n' e : (s' <= 2 * LpN (S K))%N ->
  (forall l0 rr, cfgR l0 (N.to_nat n) (enc (phiO (S K) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> [S1]^^6 *> [S0]^^(N.to_nat H) *> rr) -[tm]->*
    cfgR (ls l0 [2; 6 + 3 * N.to_nat s + N.to_nat n]%nat) (N.to_nat n') (enc (phiO (S K) (N.to_nat s'))) (tc t1 *> [S0]^^(N.to_nat e) *> rr)) ->
  lin3e20_asc.Crosses K s n G [H] [(6 + 3 * s + n)%N] s' n' e.
Proof.
  intros Hs U. split; [constructor; [lia|constructor]|]. split; [exact Hs|]. intros l0 rr. cbn [trailR btoks flat_map app].
  replace (N.to_nat (6 + 3 * s + n)) with (6 + 3 * N.to_nat s + N.to_nat n)%nat by lia. exact (U l0 rr).
Qed.
(* down from level K + j to the marker K with the deficit d, across the gap H there, then whatever the last premise says: j is the only induction *)
Lemma E_desc Bs P s n G R Bs' a Rr :
 (1<=P)%nat -> (s<=2*LpN (S P))%N -> (bOf (S P) s<=G)%N ->
 End24 ((6+3*s+n)%N::Bs) (P-1) (freshN P) 2 (G-bOf (S P) s) R Bs' a Rr ->
 End24 Bs P s n G R Bs' a Rr.
Proof.
 intros HP Hs Hb. pose proof (bOf_UO P s HP Hs).
 apply (E_shed Bs P s n (Z.of_N G-UO (S P) t1 (N.to_nat s)) G (G-bOf (S P) s)%N);
   [exact HP|exact Hs|lia|lia].
Qed.
Lemma climb K H e s' n' X bs a Rr (d : Z) : (1 <= K)%nat -> 0 <= UKg K - d ->
  (forall s n G, (s <= 2 * LpN (S K))%N -> (bOf (S K) s <= G)%N -> Z.of_N (G - bOf (S K) s) = UKg K - d ->
    lin3e20_asc.Crosses K s n G [H] [(6 + 3 * s + n)%N] s' n' e) ->
  (forall Bs, End24 Bs K s' n' e X (bs ++ (6 + 3 * s' + n')%N :: Bs) a Rr) ->
  forall j Bs s n G, (s <= 2 * LpN (S (K + j)))%N -> (bOf (S (K + j)) s <= G)%N -> Z.of_N (G - bOf (S (K + j)) s) = UKg (K + j) - d ->
  End24 Bs (K + j) s n G (trailR [H] X) (bs ++ (6 + 3 * s' + n')%N :: frB K j ++ (6 + 3 * s + n)%N :: Bs) a Rr.
Proof.
  intros HK Hd U HE. induction j as [|j IH]; intros Bs s n G Hs Hb HG.
  - rewrite Nat.add_0_r in *. exact (E_cross Bs K s n G [H] _ s' n' e X _ a Rr (U s n G Hs Hb HG) (HE _)).
  - pose proof (UKg_le K HK j) as Mo. replace (K + S j)%nat with (S (K + j)) in * by lia.
    destruct (fresh_gap (K + j) _ d ltac:(lia) HG ltac:(lia)) as [Hb' Er].
    apply (E_desc Bs (S (K + j)) s n G); [lia|exact Hs|exact Hb|]. replace (S (K + j) - 1)%nat with (K + j)%nat by lia.
    rewrite frB_S, <- app_assoc. cbn [app]. replace (K + S j)%nat with (S (K + j)) by lia. rewrite <- fresh_block.
    exact (IH _ (freshN (S (K + j))) 2%N _ (fresh_le _) Hb' Er).
Qed.
Lemma place_at K s e g : (s <= 2 * LpN (S K))%N -> (bOf (S K) s <= e)%N -> Z.of_N (e - bOf (S K) s) = UKg K + Z.of_N g -> placeB K s e = Some g.
Proof.
  intros Hs Hb E. unfold placeB. rewrite (proj2 (N.leb_le _ _) Hs), (proj2 (N.leb_le _ _) Hb). cbn [andb]. cbv zeta. rewrite E, UKg_C.
  replace (lin3d25_window.UoN K + lin3s6_kd.KdC K + Z.of_N g - lin3d25_window.UoN K - lin3s6_kd.KdC K) with (Z.of_N g) by ring.
  rewrite (proj2 (Z.leb_le 0 _) (N2Z.is_nonneg g)), N2Z.id. reflexivity.
Qed.
Lemma cross_e9 K H d : (1 <= K)%nat -> LandP K (Z.to_N (UKg K - d)) -> 0 <= UKg K - d -> (4096 <= H)%N ->
  exists s' n', (forall s n G, (s <= 2 * LpN (S K))%N -> (bOf (S K) s <= G)%N -> Z.of_N (G - bOf (S K) s) = UKg K - d ->
      lin3e20_asc.Crosses K s n G [H] [(6 + 3 * s + n)%N] s' n' (H - 4)) /\
    (s' <= 2 * LpN (S K))%N /\ 0 <= d /\ Z.of_N (6 + 3 * s' + n') = 3 * d + 14 /\ Z.of_N (bOf (S K) s') = 8 + 4 * d - UKg K.
Proof.
  intros HK HL Hd HH. destruct (lin3e15_inst.e9_child K HK _ HL) as (Hs' & Hn' & EU & ER & _). rewrite Z2N.id in EU, ER by exact Hd.
  pose proof (KR_UKg K HK) as EKR. pose proof (KR_KU K HK) as EKU. exists (exS K (Z.to_N (UKg K - d))), (exN K (Z.to_N (UKg K - d))).
  split; [|split; [exact Hs'|]; clear - Hn' EU ER EKR EKU; lia].
  intros s n G Hs Hb HG. apply (crosses_one K s n G H _ _ _ Hs'). intros l0 rr.
  assert (Er : (G - bOf (S K) s)%N = Z.to_N (UKg K - d)) by (rewrite <- HG; symmetry; apply N2Z.id). rewrite <- Er in HL |- *.
  exact (proj2 (proj2 (proj2 (proj2 (lin3e15_inst.e9_unit K HK s n G H l0 rr Hs Hb HL HH))))).
Qed.
End lin3e108_end.

Module lin3e108_l1b.
Import lin3b1_jump lin3e35_kap lin3e35_cst Znumtheory Zpow_facts lin3e108_end.
Local Open Scope Z_scope.
Lemma UKg_lo K : (1 <= K)%nat -> 8 * Z.of_N (LpN K) - 5 * Z.of_nat K - 2 <= UKg K.
Proof. intro HK. rewrite (UKg_gen K HK). pose proof (kap_kapG K) as E. pose proof (kapG_le 3 K) as H. lia. Qed.
End lin3e108_l1b.

Module lin3e678_range.
Import Individual62 lin3b1_jump lin3e15_ucls lin3e15_cross lin3e108_end.
Local Open Scope nat_scope.
Local Opaque UKg LpN.
Definition startBand cl K :=
 (2*Z.of_N (LpN K)+6-Z.of_N (ub cl)-uD cl)%Z.
Definition endBand cl K := (UKg K-Z.of_N (RloG cl K))%Z.
Lemma band_range cl K D :
 1<=K ->
 (RangeZG cl K (UKg K-D) <->
  (startBand cl K<=D<=endBand cl K /\ D<startBand cl K+2*4^Z.of_nat (S K))%Z).
Proof.
 intro H. pose proof (AP_UKg K H). unfold RangeZG,startBand,endBand. lia.
Qed.
End lin3e678_range.

Module lin3e678_band.
Import Individual62 lin3s7_blk lin3e9_inv lin3e15_ucls lin3e15_cross lin3e108_end lin3e678_range.
Local Open Scope nat_scope.
Lemma separate_exact cl K :
 1<=K ->
 (startBand cl (S K)-endBand cl K =
   11*Z.of_nat K+118+Z.of_N (lin3e9_inv.kap K)-uD cl)%Z.
Proof.
 intro J. unfold startBand,endBand,RloG. rewrite (UKg_gen K J), LpN_S. lia.
Qed.
End lin3e678_band.

Module lin3xv8_fall.
(* The nested late crossing on the tape, the nesting depth a variable.
   State: a fresh climber of level L with room deficit d (its gap is UKg L - d), in front of a trail of markers with gaps Hs.
   One contact (F_step): the climber falls j levels, leaves the marker 3 d - 10 there, pays 4 d - 12 out of the next gap H, and stands again as a fresh climber with deficit 4 d - 12 - H.  d <= 0 (F_stop): it frees the dead train of L markers and stops.
   Any number of contacts; no level, no base definition. *)
Import lin3t_round lin3m1_shed lin3k_phi lin3b1_jump lin3b2_rle lin3d25_comp lin3d27_death lin3d44_partial lin3e9_unit lin3e9_inv lin3e12_place lin3e12_ret
 lin3e24_end lin3e24_law Znumtheory lin3e20_zone lin3e26_step lin3e108_end lin3e24_coord lin3e24_law_p1.
Local Open Scope Z_scope.
Inductive Fall : nat -> Z -> list N -> list N -> nat -> N -> list N -> Prop :=
| F_stop L d g Hr : (1 <= L)%nat -> d <= 0 -> Z.of_N g = - d -> Fall L d Hr [] L g Hr
| F_step L j d H Hs bs Lf g Hr : (1 <= L)%nat -> Kd L + lin3d16_comp.Tthr L <= d -> (j = 0%nat \/ d <= UKg L) -> Z.even d = true ->
    4 * d - 12 - Z.of_N H <= UKg L ->
    Fall L (4 * d - 12 - Z.of_N H) Hs bs Lf g Hr ->
    Fall (L + j) d (H :: Hs) (bs ++ Z.to_N (3 * d - 10) :: frB L j) Lf g Hr.
Lemma Kd_ev K : Z.even (Kd K) = true.
Proof. destruct (Kd_mod4 K) as (x & E). rewrite E. apply Z.even_spec. exists (2 * x). ring. Qed.
Lemma ev_sub K d : Z.even d = true -> Z.even (Kd K - d) = true.
Proof. intro H. rewrite Z.even_sub, H, Kd_ev. reflexivity. Qed.
Lemma Kd_ge8 P : 8 <= Kd (S P).
Proof.
  induction P as [|P IH]; [cbn; lia|]. rewrite (Kd_S (S P) ltac:(lia)). pose proof (Kturn_nonneg (S P) ltac:(lia)). lia.
Qed.
Lemma contact_step Bs P (e : Z) G H R Bs' a Rr :
  e <= - lin3d16_comp.Tthr (S P) -> Z.even e = true -> Z.of_N G = Uout (S P) + e ->
  let d := Kd (S P) - e in let d' := 4 * d - 12 - Z.of_N H in
  forall h, Z.of_N h = UKg (S P) - d' ->
  End24 (Z.to_N (3 * d - 10) :: Bs) P (freshN (S P)) 2 h R Bs' a Rr ->
  End24 Bs P (freshN (S P)) 2 G (trailR [H] R) Bs' a Rr.
Proof.
  intros Hc Hev HG d d' h Hh HE. set (K := S P) in *.
  assert (HK : (1 <= K)%nat) by (unfold K; lia).
  assert (Hneg : e < 0) by (unfold lin3d16_comp.Tthr, lin3d14_kappa.e in Hc; lia).
  pose proof (Kd_ge8 P) as HKd. fold K in HKd.
  pose proof (Cdef_const K HK) as C. unfold Cdef in C.
  assert (Em : Z.to_N (3 * d - 10) = N.of_nat (3 + Z.to_nat (mE K e))).
  { rewrite (mE_deficit K e HK). unfold d. unfold lin3d16_comp.Tthr, lin3d14_kappa.e in Hc. lia. }
  rewrite Em in HE.
  apply (E_comp Bs P G H (N.of_nat (3 + Z.to_nat (mE K e))) h); [|exact HE].
  apply (lin3e24_end_p1.comp_even K e G H h HK Hc Hev HG).
  unfold Hblank, cA in *. change (lin3d18_comp.gterm 0) with 0. rewrite N_nat_Z, Hh. unfold d', d, UKg. lia.
Qed.
Lemma chain_step L H R Bs' a Rr : (1 <= L)%nat -> forall j Bs d G,
  Z.of_N G = UKg (L + j) - d -> Kd L + lin3d16_comp.Tthr L <= d -> (j = 0%nat \/ d <= UKg L) -> Z.even d = true ->
  let d' := 4 * d - 12 - Z.of_N H in forall h, Z.of_N h = UKg L - d' ->
  End24 (Z.to_N (3 * d - 10) :: frB L j ++ Bs) (L - 1) (freshN L) 2 h R Bs' a Rr ->
  End24 Bs (L + j - 1) (freshN (L + j)) 2 G (trailR [H] R) Bs' a Rr.
Proof.
  intros HL. induction j as [|j IH]; intros Bs d G HG Hlo Hhi Hev d' h Hh HE.
  - rewrite Nat.add_0_r in *. destruct L as [|P]; [lia|]. replace (S P - 1)%nat with P in * by lia. cbn [frB seq map app] in HE.
    apply (contact_step Bs P (Kd (S P) - d) G H R Bs' a Rr ltac:(lia) (ev_sub _ _ Hev) ltac:(unfold UKg in HG; lia) h).
    + replace (Kd (S P) - (Kd (S P) - d)) with d by ring. exact Hh.
    + replace (Kd (S P) - (Kd (S P) - d)) with d by ring. exact HE.
  - destruct Hhi as [Z0|Hhi]; [discriminate|].
    pose proof (UKg_le L HL j) as Mo.
    set (g1 := Z.to_N (UKg (L + j) - d)). assert (G1 : Z.of_N g1 = UKg (L + j) - d) by (unfold g1; lia).
    specialize (IH (N.of_nat (6 * Lp (L + S j) + 2) :: Bs) d g1 G1 Hlo (or_intror Hhi) Hev h Hh).
    rewrite frB_S, <- app_assoc in HE. specialize (IH HE). rewrite <- fresh_block in IH.
    pose proof (Kd_S (L + j) ltac:(lia)) as KS. replace (L + S j)%nat with (S (L + j)) in * by lia.
    replace (S (L + j) - 1)%nat with (L + j)%nat by lia.
    apply (E_shed Bs (L + j) (freshN (S (L + j))) 2 (Kd (S (L + j)) - d) G g1); [lia|apply fresh_le| | |exact IH].
    + unfold freshN, fresh. rewrite Nat2N.id. unfold UKg in HG. unfold Uout in HG. unfold Uout. lia.
    + unfold UKg in G1. lia.
Qed.
Theorem fall_end L d Hs bs Lf g Hr : Fall L d Hs bs Lf g Hr -> forall Bs G Rt, Z.of_N G = UKg L - d ->
  End24 Bs (L - 1) (freshN L) 2 G (trailR Hs (den Rt 0inf)) (bs ++ Bs) (N.of_nat (6 * Lp Lf + 2)) (trRuns (dtr Lf) (endRuns g (trailRuns Hr Rt))).
Proof.
  induction 1 as [L d g Hr HL Hd Hg|L j d H Hs bs Lf g Hr HL Hlo Hhi Hev Hn HF IH]; intros Bs G Rt HG.
  - cbn [app]. rewrite <- trailRuns_den. apply (E_free Bs L (Kd L - d) G g _ HL); unfold UKg in HG; lia.
  - change (trailR (H :: Hs) (den Rt 0inf)) with (trailR [H] (trailR Hs (den Rt 0inf))).
    set (h := Z.to_N (UKg L - (4 * d - 12 - Z.of_N H))).
    assert (Hh : Z.of_N h = UKg L - (4 * d - 12 - Z.of_N H)) by (unfold h; lia).
    apply (chain_step L H _ _ _ _ HL j Bs d G HG Hlo Hhi Hev h Hh).
    rewrite <- app_assoc. cbn [app]. exact (IH _ h Rt Hh).
Qed.
(* a landed climber (s, n) of level K whose gap leaves the deficit d: it leaves its block and falls. *)
Lemma fall_shed Bs K s n G Hs bs Lf g Hr Rt d : (1 <= K)%nat -> (s <= 2 * LpN (S K))%N -> (bOf (S K) s <= G)%N ->
  Z.of_N (G - bOf (S K) s) = UKg K - d -> Fall K d Hs bs Lf g Hr ->
  End24 Bs K s n G (trailR Hs (den Rt 0inf)) (bs ++ (6 + 3 * s + n)%N :: Bs) (N.of_nat (6 * Lp Lf + 2)) (trRuns (dtr Lf) (endRuns g (trailRuns Hr Rt))).
Proof.
  intros HK Hs' Hb HG HF. apply (E_desc Bs K s n G _ _ _ _ HK Hs' Hb).
  exact (fall_end K d Hs bs Lf g Hr HF _ _ Rt HG).
Qed.
End lin3xv8_fall.
