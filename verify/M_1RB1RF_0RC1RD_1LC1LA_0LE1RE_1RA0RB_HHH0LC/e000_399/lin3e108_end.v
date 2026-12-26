From L3 Require lin3d25_window lin3m2_rcfg lin3s6_kd.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3d25_comp lin3d27_death lin3d44_partial lin3s7_blk lin3e9_unit lin3e9_inv lin3e12_place lin3e12_ret lin3e24_end lin3e24_law lin3e24_coord lin3d18_frame lin3r20_round lin3r20_jumpc lin3e35_kap lin3e35_cst.
From Coq Require Import Znumtheory List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
    apply andb_true_intro; split; apply N.leb_le; lia.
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
  pose proof (mZ_pos h) as Hm.
  destruct (Uout_mod4 P) as [u1 E1]. destruct (Kd_mod4 P) as [k1 F1]. destruct (Uout_mod4 K) as [u2 E2]. destruct (Kd_mod4 K) as [k2 F2].
  assert (Hr4 : rK mod 4 = 1).
  { unfold rK, UKg. rewrite E1, F1, E2, F2. replace (rho - (4 * u1 + 4 * k1) + (4 * u2 + 4 * k2)) with (rho + (u2 + k2 - u1 - k1) * 4) by lia.
    rewrite Z.mod_add by lia. rewrite <- (mod_mZ_4 h), Hres. exact Hc4. }
  apply (Wok_land K h (rK mod mZ h) (Z.to_N rK)).
  - apply (Wok_down P K h c (rK mod mZ h) HW HhK HKP).
    + rewrite mod_mZ_4. exact Hr4.
    + assert (HPK : (1 <= P)%nat) by lia.
      pose proof (AP_UKg K HK) as A1. pose proof (AP_UKg P HPK) as A2.
      destruct (LpN_diff K (P - K)) as [q Eq]. replace (K + (P - K))%nat with P in Eq by lia.
      assert (Ed : exists q', 4 ^ Z.of_nat (S K) = q' * mZ h).
      { exists (4 ^ Z.of_nat (K - h)). unfold mZ. rewrite <- Z.pow_add_r by lia. f_equal. lia. }
      destruct Ed as [q' Eq'].
      assert (X : forall a b, (a - (b mod mZ h - 1)) mod mZ h = (a - (b - 1)) mod mZ h).
      { intros a b. rewrite (Z.mod_eq b (mZ h)) by lia.
        replace (a - (b - mZ h * (b / mZ h) - 1)) with (a - (b - 1) + (b / mZ h) * mZ h) by lia. apply Z.mod_add. lia. }
      rewrite X, <- Hres, X.
      assert (EL : Z.of_N (LpN P) - Z.of_N (LpN K) = q * q' * mZ h) by (rewrite Eq, Eq'; ring).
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
Lemma lean_chain K H g t Rt (d : Z) : (1 <= K)%nat ->
  LandP K (Z.to_N (UKg K - d)) -> 0 <= UKg K - d -> (4096 <= H)%N ->
  Z.of_N g = Z.of_N H - 4 * d - 12 -> Z.of_N t = 3 * d + 14 ->
  forall j Bs G, Z.of_N G = UKg (S (K + j)) - d ->
  End24 Bs (K + j) (freshN (S (K + j))) 2 G (trailR [H] (den Rt 0inf))
        (t :: frB K (S j) ++ Bs) (N.of_nat (6 * Lp K + 2)) (trRuns (dtr K) (endRuns g Rt)).
Proof.
  intros HK HL Hd HH Hg Ht. induction j as [|j IH]; intros Bs G HG.
  - rewrite Nat.add_0_r in *.
    destruct (fresh_gap K G d HK HG ltac:(lia)) as [Hb Er].
    set (s := freshN (S K)) in *. set (r := (G - bOf (S K) s)%N) in *.
    assert (Er' : r = Z.to_N (UKg K - d)) by lia.
    rewrite <- Er' in HL.
    pose proof (fun l0 rr => e9_unit K HK s 2 G H l0 rr (fresh_le (S K)) Hb HL HH) as U. cbv zeta in U. fold r in U.
    destruct (U 0inf 0inf) as (Hs' & _ & EU & ER & _).
    set (s' := exS K r) in *. set (n' := exN K r) in *.
    pose proof (KR_UKg K HK) as EKR. pose proof (KR_KU K HK) as EKU.
    assert (EPl : placeB K s' (H - 4) = Some g).
    { unfold placeB. replace ((s' <=? 2 * LpN (S K)) && (bOf (S K) s' <=? H - 4))%N with true.
      - cbv zeta.
        replace (Z.of_N (H - 4 - bOf (S K) s') - lin3d25_window.UoN K - lin3s6_kd.KdC K) with (Z.of_N g).
        + replace (0 <=? Z.of_N g) with true by (symmetry; apply Z.leb_le; lia). rewrite N2Z.id. reflexivity.
        + pose proof (UKg_C K). lia.
      - symmetry. apply andb_true_intro. split; apply N.leb_le; [exact Hs'|lia]. }
    apply (E_cross Bs K s 2 G [H] [(6 + 3 * s + 2)%N] s' n' (H - 4)%N).
    + split; [constructor; [lia|constructor]|]. split; [exact Hs'|]. intros l0 rr.
      destruct (U l0 rr) as (_ & _ & _ & _ & Run). cbn [trailR btoks flat_map app].
      replace (N.to_nat (6 + 3 * s + 2)) with (6 + 3 * N.to_nat s + N.to_nat 2)%nat by lia. exact Run.
    + cbn [app]. unfold s. rewrite fresh_block. change (frB K 1) with [N.of_nat (6 * Lp (K + 1) + 2)]. cbn [app].
      replace (K + 1)%nat with (S K) by lia.
      replace t with (6 + 3 * s' + n')%N by lia.
      exact (E_place _ K s' n' (H - 4)%N g Rt HK EPl).
  - pose proof (UKg_le K HK (S j)) as Hmono. replace (K + S j)%nat with (S (K + j)) in *  by lia.
    destruct (fresh_gap (S (K + j)) G d ltac:(lia) HG ltac:(lia)) as [Hb Er].
    specialize (IH ((6 + 3 * freshN (S (S (K + j))) + 2)%N :: Bs) (G - bOf (S (S (K + j))) (freshN (S (S (K + j)))))%N Er).
    rewrite frB_S, <- app_assoc. cbn [app]. rewrite <- fresh_block.
    replace (K + S (S j))%nat with (S (S (K + j))) by lia.
    apply (E_desc Bs (S (K + j)) (freshN (S (S (K + j)))) 2 G); [lia|apply fresh_le|exact Hb|].
    replace (S (K + j) - 1)%nat with (K + j)%nat by lia. exact IH.
Qed.
Theorem lean_end K j Bs s n G H g t Rt : (1 <= K)%nat ->
  (s <= 2 * LpN (S (K + S j)))%N -> (bOf (S (K + S j)) s <= G)%N ->
  let d := UKg (K + S j) - Z.of_N (G - bOf (S (K + S j)) s) in
  LandP K (Z.to_N (UKg K - d)) -> 0 <= UKg K - d -> (4096 <= H)%N ->
  Z.of_N g = Z.of_N H - 4 * d - 12 -> Z.of_N t = 3 * d + 14 ->
  End24 Bs (K + S j) s n G (trailR [H] (den Rt 0inf))
        (t :: frB K (S j) ++ (6 + 3 * s + n)%N :: Bs) (N.of_nat (6 * Lp K + 2)) (trRuns (dtr K) (endRuns g Rt)).
Proof.
  intros HK Hs Hb d HL Hd HH Hg Ht.
  apply (E_desc Bs (K + S j) s n G); [lia|exact Hs|exact Hb|].
  replace (K + S j - 1)%nat with (K + j)%nat by lia.
  replace (K + S j)%nat with (S (K + j)) by lia.
  apply (lean_chain K H g t Rt d HK HL Hd HH Hg Ht j).
  unfold d. replace (K + S j)%nat with (S (K + j)) by lia. lia.
Qed.
