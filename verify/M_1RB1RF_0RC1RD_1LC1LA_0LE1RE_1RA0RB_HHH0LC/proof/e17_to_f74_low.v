(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret d28_to_d44_partial d31_to_e16_pi
 d40_to_r20_jumpc e12_to_e17_bval e17_to_e19_step m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e17_ret.
Import lin3b2_rle.
Definition sRuns (L : list Sym) : list run := map (fun b => (b, 1%N)) L.
Lemma sRuns_den L : forall R r, den (sRuns L ++ R) r = L *> den R r.
Proof.
  induction L as [|b L IH]; intros R r; [reflexivity|].
  cbn [sRuns map app]. fold (sRuns L). rewrite lin3d40_bridge.den_cons1, IH. reflexivity.
Qed.
End lin3e17_ret.

Module lin3e17_valb.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3d28_dd lin3r20_round lin3r20_jumpc lin3s7_blk lin3e9_unit lin3e15_psi
 lin3e15_cross lin3e17_word lin3e17_abs lin3e17_ddj.
Local Open Scope N_scope.
Definition splitB (Z : list ps) : option (list ps) :=
  match rev Z with
  | pB :: pDp :: pB :: ru => if nfb (rev ru) then Some (rev ru) else None
  | _ => None
  end.
Lemma splitB_ok Z u : splitB Z = Some u -> Z = u ++ [pB; pDp; pB] /\ NF u.
Proof.
  unfold splitB. destruct (rev Z) as [|[] [|[] [|[] ru]]] eqn:E; try discriminate.
  destruct (nfb (rev ru)) eqn:En; [|discriminate]. intro H. injection H as <-.
  split; [|exact (nfb_NF _ En)].
  rewrite <- (rev_involutive Z), E. cbn [rev]. rewrite <- !app_assoc. reflexivity.
Qed.
Definition mergeB (q : nat) (s n G : N) (hs : list N) : option (nat * N * N) :=
  let L := lin3e0_fastphi.LpF q in
  let hb := L <? s in
  let rho := if hb then s - L - 1 else s - 1 in
  if ((2 <=? q)%nat && (1 <=? rho) && (rho <? L))%bool then
    let w := blkFast q rho in
    match absF q (Ev w) w G hs with
    | Some (Zf, Gf) =>
      match splitB Zf with
      | Some u =>
        match okGS (wEof hb u) with
        | Some (l, sl) =>
          let nA := n + cellsW w + absQ G hs - cellsW Zf in
          if ((Gf =? 2) && (62 <=? nA))%bool then Some ((length u + 6)%nat, l - sl - 1, nA + 9) else None
        | None => None
        end
      | None => None
      end
    | None => None
    end
  else None.
Theorem mergeB_ok q s n G hs PE rhoE nE g l rr : mergeB q s n G hs = Some (PE, rhoE, nE) -> 4100 <= g ->
  PE = (q + length hs + 3)%nat /\ rhoE < LpN PE /\
  cfgR l (N.to_nat n) (enc (phiO q (N.to_nat s)))
       (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat hs) (Dd *> [S0]^^(N.to_nat g) *> rr)) -[tm]->+
  cfgR l (N.to_nat nE) (enc (fst (phiFN (FE PE tE) rhoE))) (tc tE *> [S0]^^(N.to_nat (g - 4)) *> rr).
Proof.
  unfold mergeB. cbv zeta. rewrite lin3e0_fastphi.LpF_eq, blkFast_eq.
  set (hb := LpN q <? s). set (rho := if hb then s - LpN q - 1 else s - 1).
  destruct ((2 <=? q)%nat && (1 <=? rho) && (rho <? LpN q))%bool eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [Eb H3]. apply andb_prop in Eb as [H1 H2].
  apply Nat.leb_le in H1. apply N.leb_le in H2. apply N.ltb_lt in H3.
  set (w := blkN q rho).
  assert (Hw : okG w) by (apply blk_okG; exact H3).
  assert (Lw : length w = q) by apply blkN_length.
  assert (Iw : idx w = rho) by (apply idx_blkN; exact H3).
  destruct (absF q (Ev w) w G hs) as [[Zf Gf0]|] eqn:EA; [|discriminate].
  destruct (splitB Zf) as [u|] eqn:ES; [|discriminate].
  destruct (okGS (wEof hb u)) as [[l0 sl]|] eqn:EK; [|discriminate].
  destruct ((Gf0 =? 2) && (62 <=? n + cellsW w + absQ G hs - cellsW Zf))%bool eqn:Ec; [|discriminate].
  apply andb_prop in Ec as [EG Hn]. apply N.eqb_eq in EG. apply N.leb_le in Hn. subst Gf0.
  intros E Hg. injection E as EP Er En.
  destruct (splitB_ok Zf u ES) as [EZ Hu].
  destruct (e17_absorb q w G hs Zf 2 hb l (N.to_nat n) (Dd *> [S0]^^(N.to_nat g) *> rr) H1 Hw Lw ltac:(lia) EA)
    as (KZ & LZ & IZ & _ & n1 & Q & R).
  destruct (okGS_ok _ l0 sl EK) as (HokE & _ & El & Ei).
  assert (LZ' : length u = (q + length hs - 3)%nat).
  { rewrite EZ, length_app in LZ. cbn [length] in LZ. lia. }
  assert (Lu3 : (3 <= q + length hs)%nat).
  { rewrite EZ, length_app in LZ. cbn [length] in LZ. lia. }
  split; [lia|].
  split; [rewrite wE_length in El; replace PE with (length u + 6)%nat by (clear - EP Hn w;lia); (clear - Ei El Er Hn hb w;lia)|].
  destruct (reg_phi q hb w Hw Lw ltac:(lia)) as [E1 _]. rewrite Iw in E1.
  assert (Est : stOf q hb rho = s).
  { revert H2. unfold stOf, offR, rho, hb. cbn [isOdd levF].
    destruct (N.ltb_spec (LpN q) s); cbn [regN N.eqb Pos.eqb]; intro; (clear - H H2 Hn w;lia). }
  rewrite Est in E1. rewrite (proj1 (phiFN_O q s)) in E1. rewrite E1.
  eapply evstep_progress_trans; [exact R|].
  pose proof (e17_ddj_iter hb u g l (N.of_nat n1) rr Hu HokE ltac:(lia) Hg) as R2.
  rewrite Nat2N.id in R2. rewrite <- EZ in R2.
  replace (N.to_nat nE) with (N.to_nat (N.of_nat n1 + 9)) by lia.
  replace PE with (length u + 6)%nat by lia.
  replace rhoE with (idx (wEof hb u)) by lia.
  exact R2.
Qed.
End lin3e17_valb.

Module lin3e20_carry.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_comp lin3d25_train lin3d27_death lin3d28_dd lin3m2_ahalf lin3m3_child
 lin3r13_psi lin3e13_turn lin3e16_child lin3e17_valb.
Theorem e20_carry q s n G hs PE rhoE nE P0 ct P' s2 uf inc c g G2 g2 l r :
  mergeB q s n G hs = Some (PE, rhoE, nE) -> (4100 <= g)%N -> PE = S P0 ->
  childChk P0 rhoE (g - 4) ct = Some (P', s2, uf, inc, c) ->
  (Uout P0 + Kd P0 + Z.of_nat uf <= Z.of_nat G2)%Z ->
  Z.of_nat g2 = (Z.of_nat G2 - (Uout P0 + Kd P0 + Z.of_nat uf))%Z ->
  P' = (2 * PE + 1)%nat /\ PE = (q + length hs + 3)%nat /\
  cfgR l (N.to_nat n) (enc (phiO q (N.to_nat s)))
       (tc t1 *> [S0]^^(N.to_nat G) *>
        trainR (map N.to_nat hs) (Dd *> [S0]^^(N.to_nat g) *> WOv PE *> [S0]^^(c + G2) *> r)) -[tm]->+
  cfgR l (N.to_nat (inc + nE)) (enc (phiO P' (N.to_nat s2))) (tc t1 *> [S0]^^g2 *> r).
Proof.
  intros EM Hg EP HC HU Hg2.
  destruct (mergeB_ok q s n G hs PE rhoE nE g l (WOv PE *> [S0]^^(c + G2) *> r) EM Hg) as (EPE & Hr & R1).
  destruct (childChk_law _ _ _ _ _ _ _ _ _ HC) as (E1 & _).
  split; [lia|]. split; [exact EPE|].
  eapply progress_trans; [exact R1|].
  pose proof (childChk_run P0 rhoE (g - 4) ct P' s2 uf inc c l [] (N.to_nat nE) G2 g2 r HC ltac:(lia) ltac:(lia)) as R2.
  cbn [ls] in R2.
  pose proof (phiFN_eq (FE PE tE) (N.to_nat rhoE)) as EF. rewrite N2Nat.id in EF. rewrite EF. cbn [phiF fst].
  rewrite lin3d31_orbit.phiE_N, WOv_D7, lin3d31_orbit.phiO_N. subst PE.
  replace (N.to_nat (inc + nE)) with (N.to_nat inc + N.to_nat nE) by lia.
  exact R2.
Qed.
Theorem e20_carry_value P0 rhoE gbc ct P' s2 uf inc c :
  childChk P0 rhoE gbc ct = Some (P', s2, uf, inc, c) -> (s2 <= 2 * LpN P')%N ->
  (15 * psi (FO P' tE) s2 =
     22 * FF P0 ^ 2 - 120 * (Z.of_nat P0 + 3) * (FF P0 + 1) - 127
     - 30 * FF P0 * (psi (FE (S P0) tE) rhoE - Z.of_N gbc) - 15 * (Z.of_nat uf - 4))%Z /\
  (3 * (Z.of_N inc + cO P' s2) =
     3 * cE (S P0) rhoE + 3 * Z.of_N gbc + 2 * FF P0 + 12 * Z.of_nat P0 + 43 + 3 * Z.of_nat uf)%Z.
Proof. intros HC Hs. destruct (child_value _ _ _ _ _ _ _ _ _ HC Hs) as (_ & A & B). split; assumption. Qed.
End lin3e20_carry.

Module lin3e20_asc.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3s3_ret lin3d25_comp lin3d25_train lin3d27_death lin3d28_dd
 lin3m2_ahalf lin3m3_child lin3e9_inv lin3e12_inv2 lin3e12_place lin3e12_ret lin3e17_valb lin3e17_ret lin3e20_carry.
Definition Arr (l0 : side) (Bs : list N) (P : nat) (s n G : N) (R : side) : Q * tape :=
  cfgR (ls l0 (btoks Bs)) (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> R).
Definition Walk (l0 : side) (Bs : list N) (a : N) (Rr : list run) : Q * tape :=
  ls l0 (btoks Bs) {{C}}> [S1] *> [S0]^^(N.to_nat a) *> den Rr 0inf.
Definition ge2 (Bs : list N) : Prop := Forall (fun X => (2 <= X)%N) Bs.
Definition Crosses (P : nat) (s n G : N) (Gs Bs : list N) (s' n' Ge : N) : Prop :=
  ge2 Bs /\ (s' <= 2 * LpN (S P))%N /\
  forall l0 rr,
    cfgR l0 (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> trailR Gs rr) -[tm]->*
    cfgR (ls l0 (btoks Bs)) (N.to_nat n') (enc (phiO (S P) (N.to_nat s'))) (tc t1 *> [S0]^^(N.to_nat Ge) *> rr).
Lemma crosses_nil P s n G : (s <= 2 * LpN (S P))%N -> Crosses P s n G [] [] s n G.
Proof. intro H. split; [constructor|]. split; [exact H|]. intros l0 rr. apply evstep_refl. Qed.
Inductive End : list N -> nat -> N -> N -> N -> side -> list N -> N -> list run -> Prop :=
| End_place Bs P s n G g Rt :
    1 <= P -> placeB P s G = Some g ->
    End Bs P s n G (den Rt 0inf)
        ((6 + 3 * s + n)%N :: Bs) (N.of_nat (6 * Lp P + 2)) (trRuns (dtr P) (endRuns g Rt))
| End_merge Bs P s n G hs PE rhoE nE g Rt :
    mergeB (S P) s n G hs = Some (PE, rhoE, nE) -> (4100 <= g)%N ->
    (usedFN (FE PE tE) rhoE rhoE + N.of_nat (cOv PE) <= g - 4)%N ->
    End Bs P s n G (trainR (map N.to_nat hs) (Dd *> [S0]^^(N.to_nat g) *> den Rt 0inf))
        Bs (5 + 3 * rhoE + nE)%N
        (sRuns (WOv PE) ++ (S0, (g - 4 - usedFN (FE PE tE) rhoE rhoE - N.of_nat (cOv PE))%N) :: Rt)
| End_carry Bs P s n G hs PE rhoE nE g P0 ct P2 s2 uf inc c G2 g2 Gs2 Bs2 s3 n3 Ge3 R3 Bs' a Rr :
    mergeB (S P) s n G hs = Some (PE, rhoE, nE) -> (4100 <= g)%N -> PE = S P0 ->
    childChk P0 rhoE (g - 4) ct = Some (S P2, s2, uf, inc, c) ->
    (Uout P0 + Kd P0 + Z.of_nat uf <= Z.of_nat G2)%Z ->
    Z.of_N g2 = (Z.of_nat G2 - (Uout P0 + Kd P0 + Z.of_nat uf))%Z ->
    Crosses P2 s2 (inc + nE) g2 Gs2 Bs2 s3 n3 Ge3 ->
    End (Bs2 ++ Bs) P2 s3 n3 Ge3 R3 Bs' a Rr ->
    End Bs P s n G
        (trainR (map N.to_nat hs) (Dd *> [S0]^^(N.to_nat g) *> WOv PE *> [S0]^^(c + G2) *> trailR Gs2 R3))
        Bs' a Rr.
Theorem end_run l0 Bs P s n G R Bs' a Rr : End Bs P s n G R Bs' a Rr -> ge2 Bs ->
  (Arr l0 Bs P s n G R -[tm]->+ Walk l0 Bs' a Rr) /\ ge2 Bs' /\ (2 <= a)%N.
Proof.
  induction 1 as [Bs P s n G g Rt HP EPl
                 |Bs P s n G hs PE rhoE nE g Rt EM Hg Hroom
                 |Bs P s n G hs PE rhoE nE g P0 ct P2 s2 uf inc c G2 g2 Gs2 Bs2 s3 n3 Ge3 R3 Bs' a Rr
                    EM Hg EP HC HU Hg2 HX HE IH]; intro HB.
  - split; [|split; [constructor; [lia|exact HB]|lia]].
    pose proof (e12_placeB P s n G g (ls l0 (btoks Bs)) (den Rt 0inf) HP EPl) as Run.
    unfold Arr. eapply progress_evstep_trans; [exact Run|].
    unfold Walk. change (btoks ((6 + 3 * s + n)%N :: Bs)) with ([2; N.to_nat (6 + 3 * s + n)] ++ btoks Bs).
    rewrite ls_app3, trRuns_den, endRuns_den, Nat2N.id.
    replace (N.to_nat (6 + 3 * s + n)) with (6 + 3 * N.to_nat s + N.to_nat n) by lia. apply evstep_refl.
  - split; [|split; [exact HB|lia]].
    destruct (mergeB_ok (S P) s n G hs PE rhoE nE g (ls l0 (btoks Bs)) (den Rt 0inf) EM Hg) as (_ & Hr & R1).
    pose proof (phiFN_eq (FE PE tE) (N.to_nat rhoE)) as EF. rewrite N2Nat.id in EF. rewrite EF in R1. cbn [phiF fst] in R1.
    pose proof (usedFN_eq (FE PE tE) (N.to_nat rhoE) (N.to_nat rhoE)) as EU. rewrite N2Nat.id in EU.
    assert (Hr' : N.to_nat rhoE < Lp PE) by (rewrite LpN_eq in Hr; lia).
    set (g' := (g - 4 - usedFN (FE PE tE) rhoE rhoE - N.of_nat (cOv PE))%N).
    pose proof (bc_ovf_x PE (N.to_nat rhoE) l0 (btoks Bs) (N.to_nat nE) (N.to_nat g') (den Rt 0inf) Hr') as R2.
    replace (usedF (FE PE tE) (N.to_nat rhoE) (N.to_nat rhoE) + cOv PE + N.to_nat g') with (N.to_nat (g - 4)) in R2
      by (unfold g'; lia).
    unfold Arr. eapply progress_trans; [exact R1|]. eapply progress_evstep_trans; [exact R2|].
    unfold Walk, lin3w_wipe.CHr.
    rewrite sRuns_den, lin3d40_bridge.den_cons1.
    rewrite <- (app_nil_r (repeat Tp _)), rs_repP. cbn [rs].
    replace (N.to_nat (5 + 3 * rhoE + nE)) with (S (S (3 + (3 * N.to_nat rhoE + N.to_nat nE)))) by lia.
    apply evstep_refl.
  - destruct HX as (HB2 & Hs3 & RunX).
    destruct (IH ltac:(apply Forall_app; split; assumption)) as (Run3 & HB' & Ha).
    split; [|split; assumption].
    pose proof (e20_carry (S P) s n G hs PE rhoE nE P0 ct (S P2) s2 uf inc c g G2 (N.to_nat g2)
                  (ls l0 (btoks Bs)) (trailR Gs2 R3) EM Hg EP HC HU ltac:(lia)) as (_ & _ & R1).
    unfold Arr. eapply progress_trans; [exact R1|]. eapply evstep_progress_trans; [apply RunX|].
    unfold Arr in Run3. rewrite btoks_app, ls_app3 in Run3. exact Run3.
Qed.
Theorem e20_climber_walk l0 P s n G Gs Bs s1 n1 Ge R Bs' a Rr :
  Crosses P s n G Gs Bs s1 n1 Ge -> End Bs P s1 n1 Ge R Bs' a Rr ->
  (cfgR l0 (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> trailR Gs R) -[tm]->+
   Walk l0 Bs' a Rr) /\ ge2 Bs' /\ (2 <= a)%N.
Proof.
  intros (HB & Hs1 & RunX) HE.
  destruct (end_run l0 Bs P s1 n1 Ge R Bs' a Rr HE HB) as (Run & HB' & Ha).
  split; [|split; assumption]. eapply evstep_progress_trans; [apply RunX|exact Run].
Qed.
End lin3e20_asc.

Module lin3e20_zone.
Import lin3b2_rle lin3d25_train lin3d28_dd lin3m2_ahalf lin3e9_inv lin3e9_ret lin3e12_place lin3e12_ret lin3e17_val lin3e17_valb lin3e17_ret
 lin3e20_asc.
Definition lev : Type := (list N * option N * option N)%type.
Definition PEof (P : nat) : nat := (2 * P + 4)%nat.
Definition Pnx (P : nat) : nat := (4 * P + 8)%nat.
Fixpoint trailRuns (Gs : list N) (Rr : list run) : list run :=
  match Gs with [] => Rr | G :: Gs' => (S1, 6%N) :: (S0, G) :: trailRuns Gs' Rr end.
Definition runsA (P : nat) (oa : option N) (Rr : list run) : list run :=
  match oa with None => Rr | Some g => trRuns (dtr P) (endRuns g Rr) end.
Definition runsB (P : nat) (ob : option N) (Rr : list run) : list run :=
  match ob with None => Rr | Some gf => sRuns (WOv (PEof P)) ++ (S0, gf) :: Rr end.
Fixpoint runsZ (P : nat) (z : list lev) (Rt : list run) : list run :=
  match z with
  | [] => Rt
  | (Gs, oa, ob) :: z' => trailRuns Gs (runsA P oa (runsB P ob (runsZ (Pnx P) z' Rt)))
  end.
Definition denZ (P : nat) (z : list lev) (Rt : list run) : side := den (runsZ P z Rt) 0inf.
Lemma trailRuns_den Gs Rr : den (trailRuns Gs Rr) 0inf = trailR Gs (den Rr 0inf).
Proof. induction Gs as [|G Gs IH]; [reflexivity|]. cbn [trailRuns den trailR]. rewrite IH. reflexivity. Qed.
Lemma trailR_app oa : forall ob v, trailR (oa ++ ob) v = trailR oa (trailR ob v).
Proof. induction oa as [|G oa IH]; intros ob v; [reflexivity|]. cbn [app trailR]. rewrite IH. reflexivity. Qed.
Lemma denZ_cons P Gs oa ob z Rt :
  denZ P ((Gs, oa, ob) :: z) Rt = trailR Gs (den (runsA P oa (runsB P ob (runsZ (Pnx P) z Rt))) 0inf).
Proof. exact (trailRuns_den _ _). Qed.
Lemma gapsR_one X v : gapsR [X] v = [S0]^^(N.to_nat (X - 2)) *> [S1]^^6 *> v.
Proof. reflexivity. Qed.
Lemma trailR_one G v : trailR [G] v = [S1]^^6 *> [S0]^^(N.to_nat G) *> v.
Proof. reflexivity. Qed.
Lemma gapsR_cons X Bs v : gapsR (X :: Bs) v = gapsR Bs ([S0]^^(N.to_nat (X - 2)) *> [S1]^^6 *> v).
Proof. reflexivity. Qed.
Fixpoint newGs (Bs : list N) (Y : N) : N * list N :=
  match Bs with
  | [] => (Y, [])
  | X :: Bs' => let '(X1, gs) := newGs Bs' X in (X1, gs ++ [(Y - 2)%N])
  end.
Lemma gapsR_new Bs : forall Y v,
  gapsR Bs ([S0]^^(N.to_nat (Y - 2)) *> v) = [S0]^^(N.to_nat (fst (newGs Bs Y) - 2)) *> trailR (snd (newGs Bs Y)) v.
Proof.
  induction Bs as [|X Bs IH]; intros Y v; [reflexivity|].
  cbn [gapsR newGs]. specialize (IH X ([S1]^^6 *> [S0]^^(N.to_nat (Y - 2)) *> v)).
  destruct (newGs Bs X) as [X1 gs]. cbn [fst snd] in *. rewrite IH, trailR_app. reflexivity.
Qed.
Section Asc.
Lemma denA_some P g Rr : 1 <= P ->
  den (runsA P (Some g) Rr) 0inf = trainR (map N.to_nat (dtsN P)) (Dd *> [S0]^^(N.to_nat g) *> den Rr 0inf).
Proof. intro HP. unfold runsA. rewrite trRuns_den, endRuns_den. apply (dts_train P _ HP). Qed.
Lemma mergeB_PE P s n G PE rhoE nE : mergeB (S P) s n G (dtsN P) = Some (PE, rhoE, nE) -> PE = PEof P /\ 1 <= P.
Proof.
  intro EM. destruct (mergeB_ok (S P) s n G (dtsN P) PE rhoE nE 4100 0inf 0inf EM ltac:(lia)) as (E & _).
  rewrite dtsN_length in E. split; [unfold PEof; lia|].
  unfold mergeB in EM. cbv zeta in EM.
  destruct (2 <=? S P)%nat eqn:E2; [apply Nat.leb_le in E2; lia|]. cbn [andb] in EM. discriminate.
Qed.
End Asc.
End lin3e20_zone.

Module lin3f74_low.
Import lin3e20_zone.
Local Open Scope nat_scope.
Local Opaque Z.pow.
Definition tenLow D (w:list lev) := match w with (_,Some _,Some _)::_ => 3*D+9 | _ => 0 end.
Definition tenLen (w:list lev) := match w with (gs,_,_)::_ => length gs | [] => 0 end.
Definition tenShape (w:list lev) := exists gs y g rest,w=(gs,Some y,Some g)::rest /\ length gs=6.
End lin3f74_low.
