From L3 Require lin3d16_comp lin3e24_coord_p1 lin3e24_law_p1 lin3e24_end_p1 lin3d44_partial_p1 lin3d18_comp lin3d14_kappa.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3m1_shed lin3k_phi lin3b1_jump lin3b2_rle lin3d25_comp lin3d25_train lin3d27_death lin3d44_partial lin3e9_unit lin3e9_inv lin3e12_place lin3e12_ret lin3e24_end lin3e24_law.
From Coq Require Import Znumtheory List Arith Lia NArith ZArith Bool.
From L3 Require Import lin3d18_frame lin3e20_zone lin3e18_geo lin3e26_step lin3e108_end lin3e24_coord lin3e24_law_p1 lin3e24_coord_p1.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
(* lin3xv8_fall: THE NESTED LATE CROSSING ON THE TAPE, THE NESTING DEPTH A VARIABLE.
   State: a fresh climber of level L with room deficit d (its gap is UKg L - d), in front of a trail of markers with gaps Hs.
   One contact (F_step): the climber falls j levels, leaves the marker 3 d - 10 there, pays 4 d - 12 out of the next gap H, and stands again as a fresh climber with deficit 4 d - 12 - H.  d <= 0 (F_stop): it frees the dead train of L markers and stops.
   Any number of contacts; no level, no base definition. *)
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
  intros HK Hs' Hb HG HF. pose proof (bOf_UO K s HK Hs') as EB.
  apply (E_shed Bs K s n (Z.of_N G - UO (S K) t1 (N.to_nat s)) G (G - bOf (S K) s)%N); [exact HK|exact Hs'|lia|lia|].
  exact (fall_end K d Hs bs Lf g Hr HF _ _ Rt HG).
Qed.
(* the first contact: deficit d at the closing gap H; the fall starts at the contact level K with deficit df = 4 d + 12 - H. *)
Lemma fall_chain K H Hs bs Lf g Hr Rt t (d : Z) : (2 <= K)%nat ->
  LandP K (Z.to_N (UKg K - d)) -> 0 <= UKg K - d -> (4096 <= H)%N ->
  let df := 4 * d + 12 - Z.of_N H in
  0 <= df <= UKg K -> Fall K df Hs bs Lf g Hr -> Z.of_N t = 3 * d + 14 ->
  forall j Bs G, Z.of_N G = UKg (S (K + j)) - d ->
  End24 Bs (K + j) (freshN (S (K + j))) 2 G (trailR [H] (trailR Hs (den Rt 0inf)))
        (bs ++ t :: frB K (S j) ++ Bs)
        (N.of_nat (6 * Lp Lf + 2)) (trRuns (dtr Lf) (endRuns g (trailRuns Hr Rt))).
Proof.
  intros HK HL Hd HH df Hdf HF Ht. induction j as [|j IH]; intros Bs G HG.
  - rewrite Nat.add_0_r in *.
    destruct (fresh_gap K G d ltac:(lia) HG ltac:(lia)) as [Hb Er].
    set (s := freshN (S K)) in *. set (r := (G - bOf (S K) s)%N) in *.
    assert (Er' : r = Z.to_N (UKg K - d)) by lia.
    rewrite <- Er' in HL.
    pose proof (fun l0 rr => e9_unit K ltac:(lia) s 2 G H l0 rr (fresh_le (S K)) Hb HL HH) as U. cbv zeta in U. fold r in U.
    destruct (U 0inf 0inf) as (Hs' & _ & EU & ER & _).
    set (s' := exS K r) in *. set (n' := exN K r) in *.
    pose proof (KR_UKg K ltac:(lia)) as EKR. pose proof (KR_KU K ltac:(lia)) as EKU.
    apply (E_cross Bs K s 2 G [H] [(6 + 3 * s + 2)%N] s' n' (H - 4)%N).
    + split; [constructor; [lia|constructor]|]. split; [exact Hs'|]. intros l0 rr.
      destruct (U l0 rr) as (_ & _ & _ & _ & Run). cbn [trailR btoks flat_map app].
      replace (N.to_nat (6 + 3 * s + 2)) with (6 + 3 * N.to_nat s + N.to_nat 2)%nat by lia. exact Run.
    + cbn [app]. unfold s. rewrite fresh_block. change (frB K 1) with [N.of_nat (6 * Lp (K + 1) + 2)]. cbn [app].
      replace (K + 1)%nat with (S K) by lia.
      replace t with (6 + 3 * s' + n')%N by lia.
      apply (fall_shed _ K s' n' (H - 4)%N Hs bs Lf g Hr Rt df ltac:(lia) Hs'); [unfold UKg, df in *; lia|unfold UKg, df in *; lia|exact HF].
  - pose proof (UKg_le K ltac:(lia) (S j)) as Hmono. replace (K + S j)%nat with (S (K + j)) in * by lia.
    destruct (fresh_gap (S (K + j)) G d ltac:(lia) HG ltac:(lia)) as [Hb Er].
    specialize (IH ((6 + 3 * freshN (S (S (K + j))) + 2)%N :: Bs) (G - bOf (S (S (K + j))) (freshN (S (S (K + j)))))%N Er).
    rewrite (frB_S K (S j)), <- (app_assoc (frB K (S j))). cbn [app].
    replace (K + S (S j))%nat with (S (S (K + j))) by lia. rewrite <- (fresh_block (S (S (K + j)))).
    apply (E_desc Bs (S (K + j)) (freshN (S (S (K + j)))) 2 G); [lia|apply fresh_le|exact Hb|].
    replace (S (K + j) - 1)%nat with (K + j)%nat by lia. exact IH.
Qed.
Theorem fall_endD K j Bs s n G H Hs bs Lf g Hr t Rt : (2 <= K)%nat ->
  (s <= 2 * LpN (S (K + S j)))%N -> (bOf (S (K + S j)) s <= G)%N ->
  let d := UKg (K + S j) - Z.of_N (G - bOf (S (K + S j)) s) in
  let df := 4 * d + 12 - Z.of_N H in
  LandP K (Z.to_N (UKg K - d)) -> 0 <= UKg K - d -> (4096 <= H)%N ->
  0 <= df <= UKg K -> Fall K df Hs bs Lf g Hr -> Z.of_N t = 3 * d + 14 ->
  End24 Bs (K + S j) s n G (trailR [H] (trailR Hs (den Rt 0inf)))
        (bs ++ t :: frB K (S j) ++ (6 + 3 * s + n)%N :: Bs)
        (N.of_nat (6 * Lp Lf + 2)) (trRuns (dtr Lf) (endRuns g (trailRuns Hr Rt))).
Proof.
  intros HK Hs' Hb d df HL Hd HH Hdf HF Ht.
  assert (Ed0 : Z.of_N (G - bOf (S (K + S j)) s) = UKg (K + S j) - d) by (unfold d; ring).
  apply (E_desc Bs (K + S j) s n G); [lia|exact Hs'|exact Hb|]. clearbody d.
  assert (E1 : (K + S j - 1)%nat = (K + j)%nat) by (clear; lia). assert (E2 : (K + S j)%nat = S (K + j)) by (clear; lia).
  rewrite E1. rewrite E2 in *.
  exact (fall_chain K H Hs bs Lf g Hr Rt t d HK HL Hd HH Hdf HF Ht j _ _ Ed0).
Qed.
