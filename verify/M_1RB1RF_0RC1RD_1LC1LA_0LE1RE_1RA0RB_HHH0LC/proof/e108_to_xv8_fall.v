(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c3_to_d16_seeds d0_to_e18_cycle d18_to_d26_hand d25_to_e24_law_p1 d25_to_s5_absorb e12_to_e12_place e35_to_e702_origin
 e9_to_e16_pi landing r_to_t_count e0_to_e0_fastphi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e108_end.
Import lin3k_phi lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_comp lin3d27_death lin3d44_partial lin3s7_blk lin3e9_unit
 lin3e9_inv lin3e24_end lin3e24_law lin3e24_coord lin3d18_frame lin3e35_kap lin3e35_cst lin3e35_wok lin3e35_hcr.
Local Open Scope Z_scope.
Notation UKg := lin3d27_death.tollL.
Theorem UKg_gen n : (1 <= n)%nat -> UKg n = 8 * Z.of_N (LpN n) - 2 * Z.of_nat n - 2 - Z.of_N (lin3e9_inv.kap n).
Proof. intro Hn. pose proof (kap_kapG n) as E. rewrite (toll_gen n Hn). lia. Qed.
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
  pose proof (lin3z04_blk.pow_L (K + j)) as E. apply (f_equal Z.of_N) in E. rewrite N2Z.inj_pow, nat_N_Z in E. change (Z.of_N 4) with 4 in E.
  replace (Z.of_nat (S (K + j))) with (Z.of_nat (S K) + Z.of_nat j) in E by lia. rewrite Z.pow_add_r in E by lia.
  exists (q + 4 ^ Z.of_nat j). lia.
Qed.
(* The rest of the price of a contact r of size P is AP P + 2 - r - r mod 4.  Let T be a member of its class modulo 4^(h+1) that is smaller than the modulus and large
   enough for a landing.  Then every marker K from h to P that the price reaches is landed on: V >= T follows from the residue alone, since T is smaller than the modulus. *)
Definition lowAmount P h T := T mod 4 = 0 /\ 3 * Z.of_nat P + 1 <= T < mZ h /\ (T mod 16 = 12 -> 8 * Z.of_nat P + 1 <= T).
Theorem residue_lands P K h T r : (1 <= h <= K)%nat -> (2 <= K <= P)%nat -> lowAmount P h T -> (mZ h | AP P + 2 - r - r mod 4 - T) -> let x := r - UKg P + UKg K in
  6 <= x <= AP K + 1 -> Lands K x.
Proof.
  intros Hh HK (T4 & TB & T16) [q E] x Hx. pose proof (AP_UKg K ltac:(lia)) as A1. pose proof (AP_UKg P ltac:(lia)) as A2.
  destruct (LpN_diff K (P - K)) as [d D]. replace (K + (P - K))%nat with P in D by lia.
  destruct (pow_divide 4 (Z.of_nat (S h)) (Z.of_nat (S K)) ltac:(lia)) as [m M]. fold (mZ h) in M. rewrite M in D.
  assert (M16 : exists y, mZ h = 16 * y) by (exists (4 ^ Z.of_nat (h - 1)); unfold mZ; replace (Z.of_nat (S h)) with (2 + Z.of_nat (h - 1)) by lia; rewrite Z.pow_add_r by lia; reflexivity).
  destruct M16 as [y Y]. destruct (toll_mod4 K) as [u U]. destruct (toll_mod4 P) as [u' U'].
  assert (A4 : AP K mod 4 = 0) by (pose proof (lin3z04_blk.pow_L K) as L; rewrite Nat2N.inj_succ, N.pow_succ_r' in L; lia).
  assert (X4 : x mod 4 = r mod 4) by (unfold x; rewrite U, U'; replace (r - 4 * u' + 4 * u) with (r + (u - u') * 4) by ring; apply Z_mod_plus_full).
  assert (V : AP K + 2 - x - x mod 4 = T + (q + 2 * d * m) * mZ h) by (rewrite X4; unfold x; lia). clear D M U U' A2.
  set (p := q + 2 * d * m) in *. set (V0 := AP K + 2 - x - x mod 4) in *. rewrite Y in V.
  assert (V4 : V0 mod 4 = 0) by (rewrite V; replace (T + p * (16 * y)) with (T + 4 * p * y * 4) by ring; rewrite Z_mod_plus_full; exact T4).
  assert (V16 : V0 mod 16 = T mod 16) by (rewrite V; replace (T + p * (16 * y)) with (T + p * y * 16) by ring; apply Z_mod_plus_full). rewrite <- Y in V.
  assert (O : x mod 2 = 1) by (unfold V0 in V4; clear - A4 V4 E X4; lia).
  assert (Q : 0 <= p) by (destruct (Z_lt_le_dec p 0) as [N|N]; [pose proof (Z.mul_le_mono_nonneg_r p (- 1) (mZ h) ltac:(clear - TB HK; lia) ltac:(clear - N; lia)) as N1; unfold V0 in *; clear - V N1 TB T4 Hx Y; lia|exact N]).
  assert (Lo : T <= V0) by (pose proof (Z.mul_nonneg_nonneg p (mZ h) Q ltac:(lia)); lia).
  split; [lia|]. split; [exact O|]. unfold room. fold V0. split; [clear - Lo TB HK; lia|]. rewrite V16. intro N. split; [specialize (T16 N); clear - Lo T16 HK; lia|].
  pose proof (pow4_L K) as L. rewrite Nat2Z.inj_succ, Z.pow_succ_r in L by lia. rewrite (UKg_gen K ltac:(clear - HK; lia)) in A1. unfold V0. clear - A1 L Hx HK N V16 V4. lia.
Qed.
(* A class c modulo 4^(h+1) that lands from size h up to P, its least rest of the price T being small. *)
Definition window P h c := exists T, (2 <= h <= P)%nat /\ lowAmount P h T /\ 7 * T <= 2 * mZ h /\ (mZ h | AP P + 2 - c - c mod 4 - T).
Lemma window_rest P h c r : r mod mZ h = c -> exists q, AP P + 2 - r - r mod 4 = AP P + 2 - c - c mod 4 + q * mZ h.
Proof. intros <-. exists (- (r / mZ h)). pose proof (Z.div_mod r (mZ h) ltac:(pose proof (mZ_pos h); lia)) as D. rewrite mod_mZ_4. lia. Qed.
Theorem window_lands P K h c r : window P h c -> (2 <= K <= P)%nat -> (h <= K)%nat -> r mod mZ h = c -> let x := r - UKg P + UKg K in 6 <= x <= AP K + 1 -> Lands K x.
Proof.
  intros (T & Hh & Low & _ & D) HK L R. destruct (window_rest P h c r R) as [q Q]. apply (residue_lands P K h T r ltac:(lia) HK Low). rewrite Q.
  replace (AP P + 2 - c - c mod 4 + q * mZ h - T) with (AP P + 2 - c - c mod 4 - T + q * mZ h) by ring. apply Z.divide_add_r; [exact D|apply Z.divide_factor_r].
Qed.
(* The root: its class has 15 T + 32 = 320 4^ka + 12 4^(h+1). *)
Theorem root_lands ka K r : (3 <= ka)%nat -> (hK ka <= K <= PK ka)%nat -> atRoot ka r -> let x := r - UKg (PK ka) + UKg K in
  6 <= x <= AP K + 1 -> Lands K x.
Proof.
  intros Hk HK [q E]. pose proof (h_bd ka Hk) as Hh. pose proof (P_l ka) as Pl. pose proof (lK_Z ka ltac:(lia)) as Lk.
  assert (exists y, 4 ^ Z.of_nat ka = 16 * y /\ mZ (hK ka) = 1024 * (4 ^ Z.of_nat (hK ka - ka - 4) * 4 ^ Z.of_nat ka)) as (y & Ey & Em).
  { exists (4 ^ Z.of_nat (ka - 2)). unfold mZ. replace (Z.of_nat (S (hK ka))) with (5 + (Z.of_nat (hK ka - ka - 4) + Z.of_nat ka)) by lia. rewrite !Z.pow_add_r by lia. split; [|reflexivity].
    replace (Z.of_nat ka) with (2 + Z.of_nat (ka - 2)) by lia. rewrite Z.pow_add_r by lia. reflexivity. }
  set (X := 4 ^ Z.of_nat ka) in *. set (c := 4 ^ Z.of_nat (hK ka - ka - 4)) in *. assert (C : 1 <= c) by (pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (hK ka - ka - 4)) ltac:(lia) ltac:(lia)); unfold c; lia).
  assert (X1 : 64 <= X) by (change 64 with (4 ^ 3); apply Z.pow_le_mono_r; lia). assert (XM : 1024 * X <= mZ (hK ka)) by (pose proof (Z.mul_le_mono_nonneg_r 1 c X ltac:(lia) C); lia).
  set (T := AP (PK ka) + 1 - r - q * mZ (hK ka)). assert (ET : 15 * T + 32 = 320 * X + 12 * mZ (hK ka)) by (unfold T; lia).
  assert (T16 : T mod 16 = 0) by (rewrite Em, Ey in ET; clear - ET; lia).
  assert (R1 : r mod 4 = 1).
  { destruct (toll_mod4 (PK ka)) as [u U]. pose proof (lin3z04_blk.pow_L (PK ka)) as L. rewrite Nat2N.inj_succ, N.pow_succ_r' in L.
    pose proof (AP_UKg (PK ka) ltac:(lia)) as A. unfold T in T16. rewrite (mZ_4 (hK ka)) in T16. clear - T16 A U L. lia. }
  apply (residue_lands (PK ka) K (hK ka) T r); [lia|lia| |exists q; unfold T; rewrite R1; ring].
  split; [clear - T16; lia|]. split; [clear E Em Ey R1 T16; lia|]. rewrite T16. discriminate.
Qed.
Lemma UO_fresh Q : UO Q t1 (N.to_nat (freshN Q)) = Uout Q.
Proof. unfold freshN, Uout, fresh. rewrite Nat2N.id. reflexivity. Qed.
Lemma fresh_gap Q (G : N) (d : Z) : (1 <= Q)%nat -> Z.of_N G = UKg (S Q) - d -> d <= UKg Q ->
  (bOf (S Q) (freshN (S Q)) <= G)%N /\ Z.of_N (G - bOf (S Q) (freshN (S Q))) = UKg Q - d.
Proof.
  intros HQ HG Hd. pose proof (bOf_UO Q (freshN (S Q)) HQ (fresh_le (S Q))) as E. rewrite UO_fresh in E.
  unfold UKg in *. cbn [Kd] in *. lia.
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
Lemma climb K H e s' n' X a Rr (d : Z) : (1 <= K)%nat -> 0 <= UKg K - d ->
  (forall s n G, (s <= 2 * LpN (S K))%N -> (bOf (S K) s <= G)%N -> Z.of_N (G - bOf (S K) s) = UKg K - d ->
    lin3e20_asc.Crosses K s n G [H] [(6 + 3 * s + n)%N] s' n' e) ->
  (forall Bs, End24 Bs K s' n' e X ((6 + 3 * s' + n')%N :: Bs) a Rr) ->
  forall j Bs s n G, (s <= 2 * LpN (S (K + j)))%N -> (bOf (S (K + j)) s <= G)%N -> Z.of_N (G - bOf (S (K + j)) s) = UKg (K + j) - d ->
  End24 Bs (K + j) s n G (trailR [H] X) ((6 + 3 * s' + n')%N :: frB K j ++ (6 + 3 * s + n)%N :: Bs) a Rr.
Proof.
  intros HK Hd U HE. induction j as [|j IH]; intros Bs s n G Hs Hb HG.
  - rewrite Nat.add_0_r in *. exact (E_cross Bs K s n G [H] _ s' n' e X _ a Rr (U s n G Hs Hb HG) (HE _)).
  - pose proof (UKg_le K HK j) as Mo. replace (K + S j)%nat with (S (K + j)) in * by lia.
    destruct (fresh_gap (K + j) _ d ltac:(lia) HG ltac:(lia)) as [Hb' Er].
    apply (E_shed Bs (S (K + j)) s n G); [lia|exact Hs|exact Hb|]. replace (S (K + j) - 1)%nat with (K + j)%nat by lia.
    rewrite frB_S, <- app_assoc. cbn [app]. replace (K + S j)%nat with (S (K + j)) by lia. rewrite <- fresh_block.
    exact (IH _ (freshN (S (K + j))) 2%N _ (fresh_le _) Hb' Er).
Qed.
Lemma cross_land K H d : (2 <= K)%nat -> Lands K (UKg K - d) -> 32 * Z.of_nat K + 30 <= Z.of_N H ->
  exists s' n' Ge, (forall s n G, (s <= 2 * LpN (S K))%N -> (bOf (S K) s <= G)%N -> Z.of_N (G - bOf (S K) s) = UKg K - d ->
      lin3e20_asc.Crosses K s n G [H] [(6 + 3 * s + n)%N] s' n' Ge) /\
    (s' <= 2 * LpN (S K))%N /\ (6 <= Ge <= H)%N /\ 0 <= d /\
    Z.of_N (6 + 3 * s' + n') = 3 * d + 14 /\ Z.of_N (bOf (S K) s') + (Z.of_N H - Z.of_N Ge) = 12 + 4 * d - UKg K.
Proof.
  intros HK HL HH. pose proof HL as (R6 & _ & Rm & _). rewrite <- (Z2N.id (UKg K - d)) in HL by lia.
  destruct (landing K _ H HK HL HH) as (s' & n' & Ge & (Hs' & GH & ER & EU) & Run). rewrite Z2N.id in ER, EU by lia.
  pose proof (KR_UKg K ltac:(lia)) as EKR. pose proof (AP_UKg K ltac:(lia)) as A.
  exists s', n', Ge. split; [|split; [exact Hs'|]; lia].
  intros s n G Hs Hb HG. apply (crosses_one K s n G H _ _ _ Hs'). intros l0 rr. eapply evstep_trans; [exact (lin3e12_place.level_run K t1 s G l0 (N.to_nat n) _ ltac:(lia) (or_intror eq_refl) Hs Hb)|].
  replace (G - bOf (S K) s)%N with (Z.to_N (UKg K - d)) by lia. exact (Run _ rr).
Qed.
End lin3e108_end.

Module lin3e108_l1b.
Import lin3b1_jump lin3e35_kap lin3e35_cst lin3e108_end.
Local Open Scope Z_scope.
Lemma UKg_lo K : (1 <= K)%nat -> 8 * Z.of_N (LpN K) - 5 * Z.of_nat K - 2 <= UKg K.
Proof. intro HK. rewrite (UKg_gen K HK). pose proof (kap_kapG K) as E. pose proof (kapG_le 3 K) as H. lia. Qed.
End lin3e108_l1b.

Module lin3e678_range.
Import lin3b1_jump lin3e9_unit lin3e108_end.
Local Open Scope nat_scope.
Local Opaque UKg LpN.
(* The deficits D that leave a marker of size K a price between 6 and AP K. *)
Definition startBand K := (2*Z.of_N (LpN K)+6)%Z.
Definition endBand K := (UKg K-6)%Z.
Lemma band_range K D :
 1<=K -> (6<=UKg K-D<=AP K <-> startBand K<=D<=endBand K)%Z.
Proof. intro H. pose proof (AP_UKg K H). unfold startBand,endBand. lia. Qed.
End lin3e678_range.

Module lin3e678_band.
Import lin3s7_blk lin3e108_end lin3e678_range.
Local Open Scope nat_scope.
Lemma separate_exact K :
 1<=K ->
 (startBand (S K)-endBand K=2*Z.of_nat K+16+Z.of_N (lin3e9_inv.kap K))%Z.
Proof.
 intro J. unfold startBand,endBand. rewrite (UKg_gen K J), LpN_S. lia.
Qed.
End lin3e678_band.
