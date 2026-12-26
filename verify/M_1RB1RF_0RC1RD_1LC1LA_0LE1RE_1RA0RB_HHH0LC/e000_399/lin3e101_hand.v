From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d0_closure lin3e19_head lin3e52_even lin3e61_bnd lin3w_episodes.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e17_word lin3e51_wakef.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e58_hand lin3d18_frame lin3d18_late lin3e9_unit lin3e15_psi lin3s7_blk lin3r20_round lin3r20_jumpc.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma UO_ivt P : forall s, s <= 2 * Lp P ->
  (UO P t1 s mod 4 = 0)%Z /\
  forall Lam : Z, (Lam mod 4 = 0)%Z -> (4 <= Lam <= UO P t1 s)%Z ->
    exists s', 1 <= s' <= s /\ UO P t1 s' = Lam /\ UO P t1 (s' - 1) = (Lam - 4)%Z.
Proof.
  induction s as [|s IH]; intro Hs.
  - rewrite UO_zero. split; [reflexivity|]. intros Lam _ H. lia.
  - destruct (IH ltac:(lia)) as [M0 IV].
    destruct (UO_step P t1 (S s) (or_intror eq_refl) ltac:(lia)) as (c & Ec & Hc & _).
    replace (S s - 1) with s in Ec by lia.
    split.
    + rewrite Ec. destruct Hc as [-> | ->]; [rewrite Z.add_0_r; exact M0|].
      change (Z.of_nat 4) with (1 * 4)%Z. rewrite Z.mod_add by lia. exact M0.
    + intros Lam HM HL. destruct (Z.le_gt_cases Lam (UO P t1 s)) as [Hle|Hgt].
      * destruct (IV Lam HM ltac:(lia)) as (s' & H1 & H2 & H3). exists s'. split; [lia|]. split; assumption.
      * exists (S s). replace (S s - 1) with s by lia.
        assert (E : UO P t1 (S s) = Lam /\ UO P t1 s = (Lam - 4)%Z).
        { destruct Hc as [-> | ->]; [lia|]. change (Z.of_nat 4) with 4%Z in Ec.
          pose proof (Z.div_mod Lam 4 ltac:(lia)) as D1. pose proof (Z.div_mod (UO P t1 s) 4 ltac:(lia)) as D2. lia. }
        split; [lia|]. exact E.
Qed.
Lemma jump_UO P s s' g l n rr : s' <= s -> s <= 2 * Lp P ->
  exists D, Z.of_nat D = (UO P t1 s - UO P t1 s')%Z /\
    cfgR l n (enc (phiO P s)) (tc t1 *> [S0]^^(D + g) *> rr) -[tm]->*
    cfgR l (3 * (s - s') + n) (enc (phiO P s')) (tc t1 *> [S0]^^g *> rr).
Proof.
  intros H1 H2. set (F := FO P t1). assert (HF : famOK F) by (right; reflexivity).
  exists (usedF F s (s - s')). split.
  - pose proof (usedF_eq F s (s - s') HF ltac:(cbn [maxS F]; lia) ltac:(lia)) as E.
    replace (s - (s - s')) with s' in E by lia. unfold F in E. rewrite !cellsF_FO_dsum in E.
    rewrite (UO_formula P s H2), (UO_formula P s' ltac:(lia)). unfold F. lia.
  - destruct (phi_jump F s (s - s') g l n rr HF ltac:(cbn [maxS F]; lia) ltac:(lia)) as (t & _ & R).
    replace (s - (s - s')) with s' in R by lia. cbn [F phiF fst snd] in R.
    apply multistep_evstep_iff. exists t. exact R.
Qed.
Definition hbS (P s : nat) : bool := (LpN P <? N.of_nat s)%N.
Definition rhoS (P s : nat) : N := (if hbS P s then N.of_nat s - LpN P - 1 else N.of_nat s - 1)%N.
Definition blkS (P s : nat) : list ps := blkN P (rhoS P s).
Lemma fex_NF w : NF w -> fex w = 0%N.
Proof.
  induction w as [|x v IH]; [reflexivity|]. intro H. inversion H as [|? ? Hx Hv]; subst. cbn [fex]. rewrite Hx, (IH Hv). reflexivity.
Qed.
Lemma valW_NF_pos w : NF w -> w <> [] -> (1 <= valW w)%N.
Proof.
  destruct w as [|x v]; [congruence|]. intros H _. inversion H as [|? ? Hx Hv]; subst. cbn [valW].
  destruct x; cbn [nfz] in Hx; try discriminate; cbn [offp]; lia.
Qed.
Lemma rho_pos P s : 1 <= P -> s <= 2 * Lp P -> NF (blkS P s) -> (1 <= rhoS P s /\ rhoS P s < LpN P)%N.
Proof.
  intros HP Hs HN. pose proof (LpN_eq P) as EL. pose proof (LpN_pos P) as HL.
  assert (Hr : (rhoS P s < LpN P)%N).
  { unfold rhoS, hbS. destruct (N.ltb_spec (LpN P) (N.of_nat s)); lia. }
  split; [|exact Hr].
  pose proof (idx_blkN P (rhoS P s) Hr) as EI. unfold idx in EI. fold (blkS P s) in EI.
  rewrite (fex_NF _ HN) in EI.
  assert (Hne : blkS P s <> []).
  { intro E. apply (f_equal (@length ps)) in E. unfold blkS in E. rewrite blkN_length in E. cbn in E. lia. }
  pose proof (valW_NF_pos _ HN Hne). lia.
Qed.
Lemma phiO_blkS P s : 1 <= P -> s <= 2 * Lp P -> NF (blkS P s) ->
  phiO P s = 2 :: hdd (hbS P s) :: dg (blkS P s) ++ [0].
Proof.
  intros HP Hs HN. destruct (rho_pos P s HP Hs HN) as [H1 Hr].
  pose proof (stOf_phi P (hbS P s) (rhoS P s) Hr H1) as E.
  assert (Est : stOf P (hbS P s) (rhoS P s) = N.of_nat s).
  { revert H1. unfold stOf, offR, rhoS, hbS. cbn [isOdd levF].
    destruct (N.ltb_spec (LpN P) (N.of_nat s)); cbn [regN N.eqb Pos.eqb]; intro; lia. }
  rewrite Est in E. rewrite (proj1 (phiFN_O P (N.of_nat s))), Nat2N.id in E. exact E.
Qed.
Lemma rndc_false_NF X : NF X -> rndc false X = (X, false, true).
Proof.
  induction X as [|x v IH]; [reflexivity|]. intro H. inversion H as [|? ? Hx Hv]; subst.
  cbn [rndc]. rewrite (IH Hv). destruct x; cbn [nfz] in Hx; try discriminate; reflexivity.
Qed.
Lemma NF_noBp' w : NF w -> ~ In pBp w.
Proof. intros H Hi. unfold NF in H. rewrite Forall_forall in H. specialize (H _ Hi). discriminate. Qed.
Lemma dg_NF w : NF w -> Forall (fun x => x <= 1) (dg w).
Proof.
  induction w as [|x v IH]; [constructor|]. intro H. inversion H as [|? ? Hx Hv]; subst. cbn [dg].
  apply Forall_app. split; [|exact (IH Hv)].
  destruct x; cbn [nfz] in Hx; try discriminate; cbn [pdig]; repeat constructor.
Qed.
Definition LandOK (P : nat) (Lam : Z) : Prop :=
  forall s', 1 <= s' <= 2 * Lp P -> UO P t1 s' = Lam -> UO P t1 (s' - 1) = (Lam - 4)%Z -> NF (blkS P s').
Definition Kpar (P s' : nat) : list nat := 3 :: 3 :: 2 :: stk ([1; hdd (hbS P s')] ++ dg (blkS P s')).
Definition npar (sf nf s' : nat) : nat := 6 + (3 * (sf - s') + nf).
Theorem hand_law P p sf nf gf g l rr : 1 <= P -> 2 <= p -> sf <= 2 * Lp P ->
  ((UO P t1 sf - Z.of_nat gf) mod 4 = 0)%Z -> (4 <= UO P t1 sf - Z.of_nat gf)%Z ->
  LandOK P (UO P t1 sf - Z.of_nat gf) ->
  exists s', 1 <= s' <= sf /\ UO P t1 s' = (UO P t1 sf - Z.of_nat gf)%Z /\ UO P t1 (s' - 1) = (UO P t1 sf - Z.of_nat gf - 4)%Z /\
    NF (blkS P s') /\
    cfgR l nf (enc (phiO P sf)) (tc t1 *> [S0]^^gf *> fzB p ([S1] *> [S0]^^(hcost p + g) *> rr)) -[tm]->+
    cfgR (ls l (Kpar P s' ++ [O; npar sf nf s'])) 2 (enc (phiO (p - 1) (2 * Lp (p - 1) - 3))) (tc t1 *> [S0]^^g *> rr).
Proof.
  intros HP Hp Hs HM H4 HLd. set (Lam := (UO P t1 sf - Z.of_nat gf)%Z) in *.
  destruct (UO_ivt P sf Hs) as [_ IV].
  destruct (IV Lam HM ltac:(lia)) as (s' & Hs' & E1 & E2).
  pose proof (HLd s' ltac:(lia) E1 E2) as HN.
  exists s'. split; [exact Hs'|]. split; [exact E1|]. split; [exact E2|]. split; [exact HN|].
  destruct (jump_UO P sf s' 0 l nf (fzB p ([S1] *> [S0]^^(hcost p + g) *> rr)) ltac:(lia) Hs) as (D & ED & RJ).
  assert (EDg : D + 0 = gf) by lia. rewrite EDg in RJ.
  eapply evstep_progress_trans; [exact RJ|].
  rewrite (phiO_blkS P s' HP ltac:(lia) HN).
  set (X := blkS P s') in *. set (h := hdd (hbS P s')) in *.
  assert (HU : Forall (fun x => x <= 1) [h]) by (unfold h; apply hdd_le).
  pose proof (rndc_false_NF X HN) as ER.
  pose proof (hand_contact [h] HU p (fzr p) Hp (fzr_eq p) X X true X false true l (3 * (sf - s') + nf) ([S0]^^g *> rr)
                (NF_noBp' X HN) ER (NF_noBp' X HN) ER) as HC.
  change ([S0]^^0 *> ?v) with v.
  unfold fzB. rewrite lpow_add, Str_app_assoc.
  unfold Kpar, npar. fold X h. rewrite lin3e61_bnd.ls_app61. change (ls l [O; ?n]) with (lin3r_round.base l n).
  exact HC.
Qed.
Lemma okG_NF_okW w : okG w -> NF w -> okW w.
Proof.
  induction w as [|x v IH]; [exact (fun _ _ => I)|]. cbn [okG okW]. intros [Hv Hx] H. inversion H as [|? ? Hn HNv]; subst.
  split; [exact (IH Hv HNv)|]. destruct x; cbn [nfz] in Hn; try discriminate; try exact I.
  unfold idx in Hx. rewrite (fex_NF v HNv) in Hx. lia.
Qed.
Lemma stk_snoc3 D : 3 :: 3 :: 2 :: stk D = stk (D ++ [0; 1; 1]).
Proof. unfold stk. rewrite map_app, rev_app_distr. reflexivity. Qed.
Theorem parent_law P s' : 1 <= P -> s' <= 2 * Lp P -> NF (blkS P s') ->
  Forall (le 2) (Kpar P s') /\
  Forall (fun x => x <= 1) (hdd (hbS P s') :: dg (blkS P s') ++ [0; 1]) /\
  lin3e52_even.fwK (Kpar P s') = enc (2 :: (hdd (hbS P s') :: dg (blkS P s') ++ [0; 1]) ++ [1]) /\
  okG (blkS P s' ++ [pD]) /\ (1 <= idx (blkS P s' ++ [pD]))%N /\
  (idx (blkS P s' ++ [pD]) + sD (blkS P s') = 4 * idx (blkS P s') + 1)%N /\
  exists sp, sp <= 2 * Lp (S P) /\ N.of_nat sp = stOf (S P) (hbS P s') (idx (blkS P s' ++ [pD])) /\
    phiO (S P) sp = 2 :: (hdd (hbS P s') :: dg (blkS P s') ++ [0; 1]) ++ [0].
Proof.
  intros HP Hs HN. set (X := blkS P s') in *. set (hb := hbS P s') in *.
  destruct (rho_pos P s' HP Hs HN) as [H1 Hr].
  assert (HG : okG X) by (apply blk_okG; exact Hr).
  pose proof (okG_NF_okW X HG HN) as HW.
  pose proof (snoc_ok X pD HW HN ltac:(right; left; reflexivity)) as HW'.
  pose proof (okW_okG _ HW') as HG'.
  pose proof (val_snoc X pD HN) as EV. cbn [offp] in EV.
  assert (EI : idx (X ++ [pD]) = valW (X ++ [pD])) by (unfold idx; rewrite (fex_okW _ HW'); lia).
  assert (EI0 : idx X = valW X) by (unfold idx; rewrite (fex_okW _ HW); lia).
  assert (HLn : length (X ++ [pD]) = S P) by (rewrite length_app; unfold X, blkS; rewrite blkN_length; cbn; lia).
  assert (Hpos : (1 <= idx (X ++ [pD]))%N).
  { rewrite EI. apply valW_NF_pos.
    - apply Forall_app. split; [exact HN|]. repeat constructor.
    - destruct X; discriminate. }
  destruct (okG_blk _ HG') as (_ & Hlt & Hb). rewrite HLn in Hlt, Hb.
  split; [|split; [|split; [|split; [exact HG'|split; [exact Hpos|split; [rewrite EI, EI0; lia|]]]]]].
  - unfold Kpar. fold X hb. repeat (apply Forall_cons; [lia|]). apply lin3e19_head.stk_ge2.
  - apply Forall_cons; [destruct hb; cbn; lia|]. apply Forall_app. split; [apply dg_NF; exact HN|repeat constructor].
  - unfold Kpar. fold X hb. rewrite stk_snoc3. unfold lin3e52_even.fwK. fold (lin3w_episodes.fw (stk (([1; hdd hb] ++ dg X) ++ [0; 1; 1])) [Tp]).
    assert (HD : ([1; hdd hb] ++ dg X) ++ [0; 1; 1] <> []) by (cbn [app]; discriminate).
    rewrite (lin3d0_closure.fw_walk _ _ _ (walk_stk _ [Tp] HD eq_refl)).
    cbn [app inc_head tl0]. rewrite app_nil_r. rewrite <- !app_assoc. reflexivity.
  - destruct (stOf_spec (S P) hb (idx (X ++ [pD])) Hlt Hpos) as (_ & _ & _ & Hm).
    exists (N.to_nat (stOf (S P) hb (idx (X ++ [pD])))). split; [|split].
    + pose proof (LpN_eq (S P)). lia.
    + rewrite N2Nat.id. reflexivity.
    + pose proof (stOf_phi (S P) hb (idx (X ++ [pD])) Hlt Hpos) as E. rewrite Hb in E.
      rewrite (proj1 (phiFN_O (S P) _)) in E. rewrite E, dg_app. cbn [dg pdig app]. rewrite <- !app_assoc. reflexivity.
Qed.
