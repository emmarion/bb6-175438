(* 1 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d18_to_d26_hand.
From L3 Require Import d0_to_e18_cycle d25_to_s5_absorb e12_to_e12_place e27_to_e38_up e9_to_e16_pi landing r2_to_r6_sym r_to_t_count b2_to_s3_walk.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e40_cross.
Import lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3r19_jump lin3e8_arith lin3e9_unit lin3e9_inv lin3e12_place lin3e20_asc lin3e20_zone
 lin3e27_merge lin3e30_carry lin3e30_lv2 lin3e32_lv2.
(* A row of prices at size P: every gap leaves room for a landing, and every price but the last lands. *)
Definition CrossG (P : nat) (r : Z) (gs : list N) :=
  Forall (fun g => (32 * N.of_nat P + 30 <= g)%N) gs /\ Forall (Lands P) (removelast (trR (KR P) r (map gz gs))).
(* A landing takes at least 0 and at most 32 P + 24 cells of the gap behind it; Ge is what stays of the last gap. *)
Theorem crossU_run P : (2 <= P)%nat ->
  forall Gs s n G, (s <= 2 * LpN (S P))%N ->
  CrossG P (Z.of_N G - Z.of_N (bOf (S P) s)) Gs ->
  exists Bs s1 n1 Ge, Crosses P s n G Gs Bs s1 n1 Ge /\
    (Gs = [] /\ Ge = G \/ 6 <= Ge <= last Gs 0 /\ last Gs 0 <= Ge + 32 * N.of_nat P + 24)%N /\
    (Z.of_N Ge - Z.of_N (bOf (S P) s1) = rAt (KR P) (Z.of_N G - Z.of_N (bOf (S P) s)) (map gz Gs))%Z /\
    map Z.of_N (rev Bs) ++ [Z.of_N (6 + 3 * s1 + n1)] =
      Z.of_N (6 + 3 * s + n) ::
        map (fun r => KU P + 6 - 3 * r)%Z (removelast (trR (KR P) (Z.of_N G - Z.of_N (bOf (S P) s)) (map gz Gs))).
Proof.
  intros HP. induction Gs as [|G2 Gs IH]; intros s n G Hs HC.
  - exists (@nil N), s, n, G. cbn [map rAt trR removelast rev app].
    split; [apply crosses_nil; exact Hs|]. split; [left; split; reflexivity|split; reflexivity].
  - destruct HC as [Big Paid].
    pose proof (Forall_inv Big) as HG2. cbn [map trR] in Paid.
    assert (ERL : forall (x : Z) l, l <> [] -> removelast (x :: l) = x :: removelast l)
      by (intros x l Hl; destruct l; [contradiction|reflexivity]).
    rewrite ERL in Paid by apply trR_ne.
    pose proof (Forall_inv Paid) as HL. pose proof (proj1 HL) as R6.
    pose proof (Forall_inv_tail Paid) as HC.
    set (r := Z.to_N (Z.of_N G - Z.of_N (bOf (S P) s))).
    assert (Erz : (Z.of_N G - Z.of_N (bOf (S P) s) = Z.of_N r)%Z) by (unfold r; lia).
    rewrite Erz in HL, HC. destruct (meets_from P G2 r s n G ltac:(lia) (landing P r G2 HP HL ltac:(lia)) Hs ltac:(lia))
      as (s1 & n1 & G1 & (Hs1 & Near & HR & HU) & Run1).
    assert (Enext : (gz G2 + 4 * Z.of_N r - KR P = Z.of_N G1 - Z.of_N (bOf (S P) s1))%Z) by (unfold gz; lia).
    rewrite Enext in HC.
    destruct (IH s1 n1 G1 Hs1 (conj (Forall_inv_tail Big) HC)) as (Bs & s' & n' & Ge & (HB1 & Hs' & Run2) & NearL & HRl & HBl).
    exists (Bs ++ [(6 + 3 * s + n)%N]), s', n', Ge. rewrite Erz.
    split; [|split; [|split]].
    + split; [apply Forall_app; split; [exact HB1|constructor; [cbv beta; lia|constructor]]|]. split; [exact Hs'|].
      intros l0 rr. cbn [trailR]. eapply evstep_trans; [exact (Run1 l0 (trailR Gs rr))|].
      rewrite btoks_app, lin3w_wipe.ls_append. cbn [btoks flat_map app].
      replace (N.to_nat (6 + 3 * s + n)) with (6 + 3 * N.to_nat s + N.to_nat n) by lia.
      apply Run2.
    + right. destruct NearL as [[-> ->]|NearL]; [exact Near|]. destruct Gs; [cbn [last] in NearL; lia|exact NearL].
    + cbn [map rAt]. rewrite Enext. exact HRl.
    + cbn [map trR]. rewrite Enext.
      rewrite rev_app_distr. cbn [rev app map].
      rewrite ERL by apply trR_ne. cbn [map]. f_equal. rewrite HBl. f_equal. rewrite (KR_KU P ltac:(lia)) in HU. lia.
Qed.
Lemma crossU_last P gs (L6 : N) s n G : (2 <= P)%nat ->
  (s <= 2 * LpN (S P))%N ->
  CrossG P (Z.of_N G - Z.of_N (bOf (S P) s)) (gs ++ [L6]) ->
  let r := (Z.of_N G - Z.of_N (bOf (S P) s))%Z in
  let rl := rAt (KR P) r (map gz gs) in
  exists Bs s1 n1 Ge, Crosses P s n G (gs ++ [L6]) Bs s1 n1 Ge /\ contactOver P L6 rl Ge s1 n1 /\
    map Z.of_N (rev Bs) = Z.of_N (6 + 3 * s + n) :: map (fun x => KR P + 6 - 3 * x)%Z (removelast (trR (KR P) r (map gz gs))).
Proof.
  intros HP Hs HCZ r rl.
  destruct (crossU_run P HP (gs ++ [L6]) s n G Hs HCZ) as (Bs & s1 & n1 & Ge & HX & Near & ERe & EBl).
  rewrite last_last in Near. destruct Near as [[E _]|Near]; [apply app_eq_nil in E as [_ E]; discriminate|]. fold r in ERe, EBl.
  rewrite map_app in ERe, EBl. cbn [map] in ERe, EBl. rewrite rAt_snoc in ERe. rewrite trR_snoc, removelast_last in EBl.
  fold rl in ERe. rewrite (trR_split (KR P) (map gz gs) r), map_app in EBl. cbn [map] in EBl. fold rl in EBl.
  rewrite app_comm_cons in EBl. apply app_inj_tail in EBl as [EB1 EB2]. pose proof (KR_KU P ltac:(lia)) as EK. rewrite <- EK in EB1. rewrite <- EK in EB2. unfold gz in ERe.
  exists Bs, s1, n1, Ge. split; [exact HX|]. split; [|exact EB1]. split; [exact (proj1 (proj2 HX))|]. split; [exact Near|]. clear - EB2 ERe. lia.
Qed.
Theorem ascV_placeG P X r Gs ob z : 2 <= P -> CrossG P r Gs ->
  let re := rAt (KR P) r (map gz Gs) in
  let UKP := lin3d27_death.tollL P in
  (0 <= re)%Z -> (0 <= re - UKP)%Z ->
  AscV P X r ((Gs, None, ob) :: z) (Z.to_N X)
       ((map (fun x => Z.to_N (KU P + 4 - 3 * x)) (removelast (trR (KR P) r (map gz Gs))) ++ [(6 * lin3b1_jump.LpN P)%N],
         Some (Z.to_N (re - UKP)), ob) :: z).
Proof.
  intros HP HCZ re UKP Hre Hg s n G Hs EX EG.
  assert (Er : (Z.of_N G - Z.of_N (bOf (S P) s))%Z = r) by (clear - EG; lia).
  rewrite <- Er in HCZ.
  destruct (crossU_run P HP Gs s n G Hs HCZ) as (Bs & s1 & n1 & Ge & HX & _ & ERe & EBl).
  pose proof (proj1 (proj2 HX)) as Hs1.
  rewrite Er in ERe, EBl. fold re in ERe.
  assert (EPl : Places P s1 Ge (Z.to_N (re - UKP))).
  { split; [exact Hs1|]. unfold UKP in *. clear - ERe Hg. lia. }
  pose proof (ascR_place P s n G Gs ob z Bs s1 n1 Ge _ ltac:(lia) HX EPl) as HA.
  rewrite EX in EBl.
  destruct (newGs_vals Bs (6 + 3 * s1 + n1)%N _ _ EBl) as [F1 F2].
  rewrite F2, map_map in HA.
  assert (EF : fst (newGs Bs (6 + 3 * s1 + n1)%N) = Z.to_N X) by (rewrite <- F1, N2Z.id; reflexivity).
  rewrite EF in HA.
  assert (EM : map (fun x : Z => Z.to_N (KU P + 6 - 3 * x - 2)) (removelast (trR (KR P) r (map gz Gs))) =
               map (fun x : Z => Z.to_N (KU P + 4 - 3 * x)) (removelast (trR (KR P) r (map gz Gs)))).
  { apply map_ext. intro x. f_equal. lia. }
  rewrite EM in HA. exact HA.
Qed.
(* a merge over any proof of the crossing and landing *)
Section AscOf.
Variable P : nat.
Let K := KR P.
Let q := S P.
Let PE := (2 * q + 2)%nat.
Let A := (128 * 4 ^ Z.of_nat P)%Z.
Let L6 := (6 * lin3b1_jump.LpN P)%N.
Theorem row_merge s n G X rl rs gs g z Bs s1 n1 Ge rhoE nE c :
  (1<=P)%nat -> Crosses P s n G gs Bs s1 n1 Ge -> merges P s1 n1 Ge rhoE nE c ->
  (A * rl + PEc q K - psi (FE PE tE) 0 + Z.of_nat (cOv PE) <= Z.of_N g - 4)%Z ->
  costData P rl rhoE nE c ->
  map Z.of_N (rev Bs) = X :: map (fun x => K + 6 - 3 * x)%Z rs ->
  AscR P s n G ((gs, Some g, None)::z) (Z.to_N X)
       ((map (fun x => Z.to_N (K + 4 - 3 * x)) rs ++ [Z.to_N ((A + 1) * rl + OGc q K)],
         None, Some (Z.to_N (Z.of_N g - 4 - (A * rl + PEc q K - psi (FE PE tE) 0) - Z.of_nat (cOv PE)))) :: z).
Proof.
  intros HP HX EM Hroom [OG PEv] EBl. fold A K q in OG, PEv.
  assert (Ep : PEof P = PE) by (unfold PEof, PE, q; lia).
  pose proof (proj1 EM) as HrE. rewrite Ep in HrE, PEv.
  pose proof (used_psi (FE PE tE) rhoE rhoE (or_introl eq_refl)
                ltac:(change (maxSN (FE PE tE)) with (LpN PE - 1)%N; clear - HrE; lia) ltac:(clear; lia)) as EU.
  rewrite N.sub_diag in EU.
  assert (Hroom' : (c + usedFN (FE PE tE) rhoE rhoE + N.of_nat (cOv PE) <= g)%N).
  { revert Hroom EU PEv. generalize (psi (FE PE tE) rhoE), (psi (FE PE tE) 0), (A * rl)%Z, (PEc q K),
      (usedFN (FE PE tE) rhoE rhoE), (cOv PE). clear. intros. lia. }
  pose proof (ascR_merge P s n G gs g z Bs s1 n1 Ge PE rhoE nE c HX EM Ep Hroom') as HA.
  destruct (newGs_labels _ _ _ (5+3*rhoE+nE)%N _ EBl) as [F1 F2].
  rewrite F1,F2 in HA.
  assert (E1 : (5+3*rhoE+nE-2)%N = Z.to_N ((A + 1) * rl + OGc q K)).
  { revert OG. generalize ((A + 1) * rl)%Z, (OGc q K). clear. intros. lia. }
  assert (E2 : (g - c - usedFN (FE PE tE) rhoE rhoE - N.of_nat (cOv PE))%N =
               Z.to_N (Z.of_N g - 4 - (A * rl + PEc q K - psi (FE PE tE) 0) - Z.of_nat (cOv PE))).
  { revert EU PEv Hroom'. generalize (psi (FE PE tE) rhoE), (psi (FE PE tE) 0), (A * rl)%Z, (PEc q K),
      (usedFN (FE PE tE) rhoE rhoE), (cOv PE). clear. intros. lia. }
  rewrite E1, E2 in HA. exact HA.
Qed.
End AscOf.
End lin3e40_cross.
