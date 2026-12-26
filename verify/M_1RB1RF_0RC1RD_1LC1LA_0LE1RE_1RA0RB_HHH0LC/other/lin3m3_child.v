From BusyCoq Require BB62 Helper TM.
From L3 Require lin3c9_glue lin3d23_casc lin3d31_orbit lin3e0_fastphi lin3e1b_fastphi2 lin3m3_reent lin3s_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3c2_phi lin3d25_comp lin3d27_death lin3d31_child lin3m1_ucert lin3b2_fast.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Definition stepIncN (st : step) : N := let '(k1, gc, k2, P2, s2) := st in (3 * N.of_nat k2 + 3 * k1)%N.
Definition chainIncN (cs : list step) (fin : step) : N := fold_right (fun st acc => (stepIncN st + acc)%N) (stepIncN fin) cs.
Lemma chainIncN_eq cs fin : N.to_nat (chainIncN cs fin) = chainInc cs fin.
Proof.
  assert (E : forall st, N.to_nat (stepIncN st) = stepInc st)
    by (intros [[[[k1 gc] k2] P2] s2]; unfold stepIncN, stepInc; lia).
  induction cs as [|st cs IH]; [apply E|].
  change (chainIncN (st :: cs) fin) with (stepIncN st + chainIncN cs fin)%N.
  rewrite chainInc_cons, N2Nat.inj_add, E, IH. reflexivity.
Qed.
Definition incOf (cs : list step) (fin : step) (kr : nat) (k1 : N) : N := (chainIncN cs fin + 3 * N.of_nat kr + 3 + 3 * k1)%N.
Lemma incOf_eq cs fin kr k1 : N.to_nat (incOf cs fin kr k1) = (chainInc cs fin + 3 * kr + 3 + 3 * N.to_nat k1)%nat.
Proof. unfold incOf. rewrite <- chainIncN_eq. lia. Qed.
Definition VplN (Pb : nat) : list rt := enc (dg (blkFast Pb (lin3e0_fastphi.LpF Pb - 1)) ++ [0%nat]).
Lemma VplN_eq Pb : VplN Pb = Vpl Pb.
Proof.
  unfold VplN, Vpl, WP. rewrite blkFast_eq, lin3e0_fastphi.LpF_eq. pose proof (Lp_pos Pb).
  replace (LpN Pb - 1)%N with (N.of_nat (Lp Pb - 1)) by (rewrite LpN_eq; lia).
  rewrite blkN_eq. reflexivity.
Qed.
Definition cert : Type := (N * nat * nat * nat * N * list step * step)%type.
Definition childChk (P : nat) (rho gbc : N) (ct : cert) : option (nat * N * nat * N * nat) :=
  let '(k1, gc, kr, P0, s0, cs, fin) := ct in
  if (Nat.leb 2 P && (k1 <=? rho)%N && (rho <=? LpN (S P) - 1)%N && Nat.leb gc 3 &&
      (usedFN (FE (S P) tE) rho k1 + N.of_nat gc =? gbc)%N)%bool then
  match dsweep (VplN (S P)) tE with
  | Some (Yd, tE, c) =>
    if rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) then
    match enc (phiEN (S P) (rho - k1)) with
    | Tp :: T1 :: W =>
      match lin3s_frame.psweep [3] W with
      | Some (2 :: s :: K) =>
        if forallb (Nat.leb 2) (s :: K) then
        match iterC kr (lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE gc) s ++ K) [Tp]) tE with
        | Some (Y, tE, ur) =>
          if (rts_eqb Y (enc (phiON P0 s0)) && (N.of_nat ur <=? 6 * LpN P)%N)%bool then
          match chainb P0 s0 (6 * LpN P - N.of_nat ur) (gapsN (P - 1) ++ [6%N]) cs fin with
          | Some (P', s', uf) => Some (P', s', uf, incOf cs fin kr k1, c)
          | None => None
          end
          else None
        | _ => None
        end
        else None
      | _ => None
      end
    | _ => None
    end
    else None
  | _ => None
  end
  else None.
Theorem childChk_run P rho gbc ct P' s' uf inc c lb K0 n G2 g r :
  childChk P rho gbc ct = Some (P', s', uf, inc, c) ->
  (Kd P + Z.of_nat uf <= Z.of_nat G2 - Uout P)%Z ->
  Z.of_nat g = (Z.of_nat G2 - Uout P - Kd P - Z.of_nat uf)%Z ->
  cfgR (ls lb K0) n (enc (phiEN (S P) rho))
    (tc tE *> [S0]^^(N.to_nat gbc) *> D7 (Vpl (S P)) (tc tE *> [S0]^^(c + G2) *> r))
  -[tm]->+ cfgR (ls lb K0) (N.to_nat inc + n) (enc (phiON P' s')) (tc t1 *> [S0]^^g *> r).
Proof.
  destruct ct as [[[[[[k1 gc] kr] P0] s0] cs] fin]. unfold childChk.
  destruct (Nat.leb 2 P && (k1 <=? rho)%N && (rho <=? LpN (S P) - 1)%N && Nat.leb gc 3 &&
            (usedFN (FE (S P) tE) rho k1 + N.of_nat gc =? gbc)%N)%bool eqn:Eb; [|discriminate].
  repeat (apply andb_prop in Eb as [Eb ?]).
  match goal with H1 : Nat.leb 2 P = true, H2 : (k1 <=? rho)%N = true, H3 : (rho <=? _)%N = true,
                  H4 : Nat.leb gc 3 = true, H5 : (_ =? gbc)%N = true |- _ =>
    apply Nat.leb_le in H1; apply N.leb_le in H2; apply N.leb_le in H3; apply Nat.leb_le in H4;
    apply N.eqb_eq in H5; rename H1 into HP, H2 into Hk, H3 into Hr, H4 into Hg, H5 into Hgbc end.
  destruct (dsweep (VplN (S P)) tE) as [[[Yd [| | | |]] c0]|] eqn:Ed; try discriminate.
  destruct (rts_eqb Yd _) eqn:EY; [|discriminate]. apply rts_eqb_eq in EY.
  destruct (enc (phiEN (S P) (rho - k1))) as [|[] [|[] W]] eqn:EW; try discriminate.
  destruct (lin3s_frame.psweep [3] W) as [[|[|[|[|]]] [|s K]]|] eqn:Ep; try discriminate.
  destruct (forallb (Nat.leb 2) (s :: K)) eqn:EF; [|discriminate].
  destruct (iterC kr (lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE gc) s ++ K) [Tp]) tE)
    as [[[Y [| | | |]] ur]|] eqn:Ei; try discriminate.
  destruct (rts_eqb Y (enc (phiON P0 s0)) && (N.of_nat ur <=? 6 * LpN P)%N)%bool eqn:Eb2; [|discriminate].
  apply andb_prop in Eb2 as [EY2 Hu]. apply rts_eqb_eq in EY2. subst Y. apply N.leb_le in Hu.
  destruct (chainb P0 s0 (6 * LpN P - N.of_nat ur) (gapsN (P - 1) ++ [6%N]) cs fin) as [[[P1 s1] u1]|] eqn:Ec;
    [|discriminate].
  intro H. injection H as <- <- <- <- <-. intros HG Hgz.
  rewrite VplN_eq in Ed. rewrite EY in Ed.
  rewrite lin3m3_reent.phiONW2_fresh in Ed by lia.
  pose proof (child_entry_u P rho k1 gc W s K c0 _ kr ur P0 s0 cs fin P1 s1 u1 lb K0 n G2 g r HP Hk Hr Hg EW Ep EF
                Ed eq_refl Ei ltac:(lia) Ec HG Hgz) as R.
  replace (N.to_nat gbc) with (N.to_nat (usedFN (FE (S P) tE) rho k1) + gc) by lia.
  rewrite incOf_eq.
  exact R.
Qed.
Theorem childChk_cert P rho gbc ct P' s' uf inc c :
  childChk P rho gbc ct = Some (P', s', uf, inc, c) ->
  ChildCertU (S P) (N.to_nat rho) (N.to_nat gbc) P' (N.to_nat s') c (Uout P + Kd P + Z.of_nat uf)%Z (N.to_nat inc).
Proof.
  intros Hc lb K0 n G2 g r HU Hg.
  rewrite lin3d31_orbit.phiE_N, lin3d31_orbit.phiO_N.
  exact (childChk_run P rho gbc ct P' s' uf inc c lb K0 n G2 g r Hc ltac:(lia) ltac:(lia)).
Qed.
Fixpoint bsearch (fuel : nat) (F : fam) (s G lo hi : N) : N :=
  match fuel with
  | O => lo
  | S f =>
    if (hi <=? lo)%N then lo else
    let mid := ((lo + hi + 1) / 2)%N in
    if (usedFN F s mid <=? G)%N then bsearch f F s G mid hi else bsearch f F s G lo (mid - 1)
  end.
Definition jumpK (F : fam) (s G : N) : N := bsearch (2 * N.to_nat (N.size s) + 4) F s G 0 s.
Definition usedW (F : fam) (s k : N) : N :=
  (3 * k + N.of_nat (cellsP (lin3e1b_fastphi2.phiFNW2 F (s - k))) - N.of_nat (cellsP (lin3e1b_fastphi2.phiFNW2 F s)))%N.
Fixpoint bsearchW (fuel : nat) (F : fam) (s G lo hi : N) : N :=
  match fuel with
  | O => lo
  | S f =>
    if (hi <=? lo)%N then lo else
    let mid := ((lo + hi + 1) / 2)%N in
    if (usedW F s mid <=? G)%N then bsearchW f F s G mid hi else bsearchW f F s G lo (mid - 1)
  end.
Definition jumpKW (F : fam) (s G : N) : N :=
  let c0 := N.of_nat (cellsP (lin3e1b_fastphi2.phiFNW2 F s)) in
  let hi := N.min s ((G + c0) / 3) in
  let lo := (hi - (2 * c0 + 8))%N in
  if N.leb (usedW F s lo) G then bsearchW (2 * N.to_nat (N.size (hi - lo)) + 4) F s G lo hi
  else bsearchW (2 * N.to_nat (N.size s) + 4) F s G 0 s.
Fixpoint rt2dg (X : list rt) (k : nat) : option (list nat) :=
  match X with
  | [] => if Nat.eqb k 0 then Some [] else None
  | Tp :: X' => rt2dg X' (S k)
  | T1 :: X' => option_map (cons (S k)) (rt2dg X' 0)
  | T0 :: X' => if Nat.eqb k 0 then option_map (cons 0%nat) (rt2dg X' 0) else None
  end.
