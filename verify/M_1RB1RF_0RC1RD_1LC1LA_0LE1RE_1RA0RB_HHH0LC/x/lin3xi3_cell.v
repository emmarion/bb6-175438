(* lin3xi3_cell: the collision of lin3xi3_desc as a FOLD on the register (kind, head, pairs, value), with the count of cells (vlow_ok), then both words composed (coll_motion). *)
From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b1_jump lin3c1_entry lin3c3_marker lin3e0_fastphi lin3e105_skel lin3e106_cons lin3e107_cfold lin3e111_conv lin3e126_foldz lin3e136_frz lin3e17_val lin3e51_wakef lin3e683_rank lin3e758_atom lin3e758_cash lin3e758_cost lin3e758_floor lin3e758_ice lin3e758_width lin3e82_word lin3e93_frz lin3e93_sweep lin3e98_frz0 lin3i03_meter lin3k_phi lin3r_round lin3r_rules lin3s7_blk lin3v07_zero lin3w58_cell lin3w58_desc lin3w58_frzn lin3w58_life.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump lin3k_phi lin3c1_entry lin3e0_fastphi lin3e17_val lin3e82_word lin3e51_wake lin3e51_wakef lin3e105_skel lin3e107_cfold lin3e126_foldz lin3e111_conv lin3e758_cash lin3e758_atom lin3e758_cost lin3e758_width lin3e758_floor lin3e758_ice lin3e683_rank lin3i03_meter lin3e93_frz lin3e98_frz0 lin3e136_frz lin3v07_zero lin3w58_frzn lin3w58_life lin3w58_desc lin3w58_cell lin3w58_tight lin3e93_sweep lin3xi3_desc.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e111_marg.BQ vmk vend.
(* e, the room left; R, the blanks behind the last debris of the refrozen word; Y = need + R, the gap behind it *)
Definition collE (p : nat) (g1 : N) : N := (g1 + 8 * LpN p - bnE p)%N.
Definition collX (p : nat) (g1 : N) : N := (3 * collE p g1 + 20)%N.
Definition collR (p : nat) (g1 : N) : N := (6 * LpN (p + 1) - 8 * LpN p - 2 * collE p g1 - 20)%N.
Definition collY (p : nat) (g1 : N) : N := (bnE p + collR p g1)%N.
Definition collB (p : nat) (g1 : N) : bool :=
  let e := collE p g1 in let L := LpN p in let qz := N.of_nat p in
  (Nat.leb 2 p && N.leb (bnE p) (g1 + 8 * L) && N.leb (N.of_nat (polyL p) + 12 * qz) (2 * e)
   && (N.leb (e + 12) (3 * L) || (N.leb (3 * L + 5 * qz) e && N.leb (e + 11) (6 * L))) && N.eqb (e mod 4) 3)%bool.
Lemma collB_ok p g1 : collB p g1 = true ->
  2 <= p /\ bandE p (N.to_nat (collE p g1)) /\ (g1 + 8 * LpN p = collE p g1 + bnE p)%N.
Proof.
  unfold collB. cbv zeta. intro H. repeat (apply andb_true_iff in H as [H ?]).
  apply Nat.leb_le in H. apply N.leb_le in H3, H2. apply N.eqb_eq in H0.
  assert (E : (g1 + 8 * LpN p = collE p g1 + bnE p)%N) by (unfold collE; lia).
  split; [exact H|]. split; [|exact E]. unfold bandE. pose proof (LpN_eq p) as EL. generalize dependent (collE p g1). intros e. intros.
  assert (E4 : N.to_nat e mod 4 = 3) by (change 4 with (N.to_nat 4) at 1; rewrite <- N2Nat.inj_mod, H0; reflexivity).
  generalize dependent (polyL p). intros pol. intros. split; [clear - H2; lia|]. split; [|exact E4].
  apply orb_true_iff in H1 as [H1|H1]; [left; apply N.leb_le in H1; lia|right].
  apply andb_true_iff in H1 as [A B]. apply N.leb_le in A, B. lia.
Qed.
Lemma collY_eq p g1 : collB p g1 = true -> (0 <= Z.of_N (6 * LpN (p + 1)) - Z.of_N (8 * LpN p) - 2 * Z.of_N (collE p g1) - 20)%Z /\
  Z.to_nat (gapYn p (p + 1) (N.to_nat (collE p g1))) = N.to_nat (collY p g1).
Proof.
  intro H. destruct (collB_ok p g1 H) as (Hp & (B1 & B2 & B3) & _).
  pose proof (cwx_fzcl p ltac:(lia)) as C. pose proof (frz_room0 p) as R.
  assert (EL : Lp (p + 1) = 4 * Lp p + 1) by (replace (p + 1) with (S p) by lia; reflexivity).
  pose proof (Lp_ge5 p ltac:(lia)) as H5.
  pose proof (LpN_eq (p + 1)) as E1. pose proof (LpN_eq p) as E2.
  split; [lia|]. unfold gapYn, collY, collR, bnE. lia.
Qed.
Definition cbehL (p P1 e g : nat) : list sym := fzBL p (Z.to_nat (gapYn p P1 e)) ++ fbL P1 g.
Lemma cbeh_L p P1 e g r : cbeh p P1 e g r = cbehL p P1 e g *> r.
Proof. unfold cbehL, cbeh. rewrite !Str_app_assoc, <- fbehind_L, <- fzB_L. reflexivity. Qed.
Definition vlow (s : sst) (p : nat) (X0 : N) : option sst :=
 match s with
 | (KE,[hd],q,Iv) =>
   if Nat.eqb (bres Iv) 0 then
    (if andb (andb (andb (Z.leb (Z.of_nat hd) 1) (Z.leb 0 (lval [hd] q Iv)))
         (Z.leb (2*lval [hd] q Iv+4*(mf0Z (Z.of_nat q)+1)+12*Z.of_nat q+16) (8*p4 q*(Z.of_nat hd+1))))
         (Z.leb (4*(mf0Z (Z.of_nat q)+1)+12*Z.of_nat q+12) (Z.of_N X0))
     then Some (KE,[],S q,(-2*Iv-4+8*p4 q-Z.of_N X0)%Z) else None)
   else None
 | _ => None
 end.
Theorem vlow_ok s p g1 g s1 : collB p g1 = true -> vlow s p (collX p g1) = Some s1 ->
  let e := N.to_nat (collE p g1) in
  forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s1 W' G' /\
  cfgS s W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(N.to_nat g1) *> fzB (p + 1) ([S0]^^(Nfz (p + 1) + g) *> r))) -[tm]->*
  cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> cbeh p (p + 1) e g r) /\
  n' + clS s1 W' + N.to_nat G' + length (cbehL p (p + 1) e g) = n + clS s W + N.to_nat G + length (tfarL p (N.to_nat g1) (p + 1) g).
Proof.
  intros HB HV e W G HR. destruct (collB_ok p g1 HB) as (Hp & HE & Eg). fold e in HE.
  destruct s as [[[k Hd] q] Iv]. pose proof HR as (Hne & LW & HH & HX).
  unfold vlow in HV. destruct k; try discriminate HV.
  destruct Hd as [|hd [|hd2 Hd]]; try discriminate HV.
  destruct (Nat.eqb (bres Iv) 0) eqn:CO; [|discriminate]. apply Nat.eqb_eq in CO.
  match type of HV with (if ?c then _ else _) = _ => destruct c eqn:C; [|discriminate] end.
  bools. apply Some_inj in HV. cbn [cfgS clS kT isV] in *.
  pose proof (frz_room0 p) as HN. pose proof (LpN_eq p) as EL.
  assert (EX : N.to_nat (collX p g1) = 3 * e + 20) by (unfold collX, e; lia).
  assert (ER : Z.of_N (collX p g1) = Z.of_nat (3 * e + 20)) by lia.
  assert (Hg : N.to_nat g1 + rl (Tp :: T1 :: fzr p) = e + 4 * p + 12) by (unfold e, bnE in *; lia).
  rewrite mf0_Z in *.
  destruct (landingC KE [hd] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EXv & EXl & R). rewrite ?p4_eq in *. rewrite CO in *.
  destruct (coll_law p (p + 1) (fzr p) Hp ltac:(lia) (fzr_eq p) e (N.to_nat g1) g HE Hg hd X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
    as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
  rewrite LX in *.
  assert (ES : s1 = (KE, [], S q, -2 * Iv - 4 + 8 * 4 ^ Z.of_nat q - Z.of_nat (3 * e + 20))%Z) by (subst s1; repeat f_equal; lia).
  rewrite ES.
  apply (fin_stepC KE [hd] Iv W G KE [] (S q) (-2 * Iv - 4 + 8 * 4 ^ Z.of_nat q)%Z (3 * e + 20) (4 * (mf0 q + 1) + 12 * q + 12) X
          (fun r => fzB p ([S0]^^(N.to_nat g1) *> fzB (p + 1) ([S0]^^(Nfz (p + 1) + g) *> r))) (fun r => cbeh p (p + 1) e g r) _ _
          (tfar_L p (N.to_nat g1) (p + 1) g) (cbeh_L p (p + 1) e g)).
  - intros l n r. rewrite CO. apply R.
  - lia.
  - exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [reflexivity|].
    split; [lia|]. split; [lia|]. rewrite CO. intros l0 n0 r0. cbv beta. apply progress_evstep. apply RL.
Qed.
Definition vcoll (s : sst) (p : nat) (g1 g2 : N) : option sst :=
  if (collB p g1 && N.leb (bnE (p + 1)) g2)%bool then
  match vlow s p (collX p g1) with None => None | Some b =>
  match vfrzN b p (collY p g1) with None => None | Some c =>
  match vtrain c (dtsN p) with None => None | Some d =>
  match vend d false (collR p g1) with None => None | Some u =>
  match vtrain u (dtsN (p + 1)) with None => None | Some v =>
    vend v false (g2 - bnE (p + 1)) end end end end end
  else None.
Theorem coll_motion s p g1 g2 t : vcoll s p g1 g2 = Some t -> StepM s (tightO p g1 g2) (tightL p g1 g2) t.
Proof.
  unfold vcoll. intro H.
  destruct (collB p g1 && N.leb (bnE (p + 1)) g2)%bool eqn:C0; [|discriminate]. apply andb_true_iff in C0 as [CB CG]. apply N.leb_le in CG.
  destruct (vlow s p _) as [b|] eqn:E1; [|discriminate].
  destruct (vfrzN b _ _) as [c|] eqn:E3; [|discriminate]. destruct (vtrain c _) as [d|] eqn:E4; [|discriminate].
  destruct (vend d _ _) as [u|] eqn:E5; [|discriminate]. destruct (vtrain u _) as [v|] eqn:E6; [|discriminate].
  destruct (collB_ok p g1 CB) as (Hp & HE & Eg). destruct (collY_eq p g1 CB) as (_ & EY).
  set (g := N.to_nat (g2 - bnE (p + 1))).
  assert (G2 : N.to_nat g2 = Nfz (p + 1) + g) by (unfold g, bnE in *; lia).
  assert (ER : collR p g1 = (collY p g1 - bnE p)%N) by (unfold collY; lia).
  pose proof (StepOKC_trans c _ _ d _ _ u (vtrainC_ok (dtsN p) c d E4) (vendC_ok d false (collR p g1) u E5)) as S1.
  pose proof (StepOKC_trans u _ _ v _ _ t (vtrainC_ok (dtsN (p + 1)) u v E6) (vendC_ok v false (g2 - bnE (p + 1)) t H)) as S2.
  assert (OA : forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep u W' G' /\
     cfgS s W l n ([S0]^^(N.to_nat G) *> tightO p g1 g2 r) -[tm]->* cfgS u W' l n' ([S0]^^(N.to_nat G') *> fbehind (p + 1) g r) /\
     n' + clS u W' + N.to_nat G' + length (fbL (p + 1) g) = n + clS s W + N.to_nat G + tightL p g1 g2).
  { intros W G HR l n r.
    destruct (vlow_ok s p g1 g b CB E1 W G HR l n r) as (W2 & G2' & n2 & HR2 & R2 & Q2).
    unfold cbeh in R2. rewrite EY in R2.
    destruct (vfrzN_ok b _ _ c E3 W2 G2' HR2 l n2 (fbehind (p + 1) g r)) as (W3 & G3 & n3 & HR3 & R3 & Q3).
    destruct (S1 W3 G3 HR3 l n3 (fbehind (p + 1) g r)) as (W4 & G4 & n4 & HR4 & R4 & Q4).
    exists W4, G4, n4. split; [exact HR4|]. split.
    - unfold tightO. rewrite G2. eapply evstep_trans; [exact R2|]. eapply evstep_trans; [exact R3|]. rewrite <- ER. exact R4.
    - unfold tfarL, cbehL in Q2. rewrite !length_app in Q2. rewrite EY in Q2. rewrite <- ER in Q3. rewrite fbL_len in Q3.
      unfold tightL. rewrite G2. change (length (endc false)) with 14 in Q4. lia. }
  assert (OK : StepOKC s (tightO p g1 g2) (tightL p g1 g2) t).
  { intros W G HR l n r. destruct (OA W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & Q1).
    destruct (S2 W1 G1 HR1 l n1 r) as (W2 & G2' & n2 & HR2 & R2 & Q2). exists W2, G2', n2. split; [exact HR2|]. split.
    - eapply evstep_trans; [exact R1|]. unfold fbehind. rewrite <- lin3e51_wakef.dts_dtsN. exact R2.
    - rewrite fbL_len in Q1. change (length (endc false)) with 14 in Q2. unfold g in Q1. lia. }
  split; [exact OK|]. intro A.
  assert (U : valid u). { destruct A as (W & G & R). destruct (OA W G R 0inf 0 0inf) as (W1 & G1 & n1 & HR1 & _). exists W1, G1. exact HR1. }
  pose proof (train_rank _ _ _ E6) as T6. rewrite dtsN_length in T6. pose proof (train_rank _ _ _ E4) as T4.
  pose proof (end_rank _ _ _ _ H) as T7. pose proof (end_rank _ _ _ _ E5) as T5.
  assert (T3 : rank b <= rank c).
  { clear -E3. destruct b as [[[k hd] q] I]. unfold vfrzN in E3. destruct k; try discriminate E3. destruct hd as [|x [|y hd]]; price_branches E3. }
  assert (WK : rank s <= rank b /\ canStart s).
  { clear -E1. destruct s as [[[k hd] q] I]. unfold vlow in E1. destruct k; try discriminate E1.
    destruct hd as [|x [|y hd]]; try discriminate E1. destruct (Nat.eqb (bres I) 0); [|discriminate]. split.
    - price_branches E1.
    - lower_cases E1. }
  destruct WK as (WK & FL).
  assert (WP : (Z.of_nat (tightL p g1 g2) <= 68 * p4 (p + 1) + Z.of_N (g2 - bnE (p + 1)))%Z).
  { pose proof (lin3e758_width.cell_rate p) as C1. pose proof (lin3e758_width.cell_rate (p + 1)) as C2.
    assert (P1 : p4 (p + 1) = (4 * p4 p)%Z) by (replace (p + 1) with (S p) by lia; apply lin3e105_skel.p4S'). pose proof (p4_pos p) as P0.
    pose proof (frz_room0 (p + 1)) as HN. pose proof (frz_room0 p) as HN0.
    assert (Hg1 : N.to_nat g1 <= Nfz p).
    { destruct HE as (_ & HE & _). pose proof (LpN_eq p). unfold bnE in Eg. assert (Ee : N.of_nat (N.to_nat (collE p g1)) = collE p g1) by apply N2Nat.id.
      generalize dependent (N.to_nat (collE p g1)). intros. lia. }
    unfold tightL, fzBL. rewrite !length_app, !flat_len, !lpow_length. cbn [length rl rtl] in *. unfold bnE in *. lia. }
  exact (frozen_cost s (p + 1) (g2 - bnE (p + 1))%N _ v t A FL ltac:(lia) ltac:(lia) ltac:(lia) (end_atom _ _ _ _ (train_paid _ _ _ U E6) H) WP).
Qed.
