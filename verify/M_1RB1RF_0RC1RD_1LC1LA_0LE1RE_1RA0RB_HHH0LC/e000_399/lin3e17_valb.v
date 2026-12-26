From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3d28_dd lin3r20_round lin3r20_jumpc lin3s7_blk lin3e9_unit lin3e15_psi lin3e15_cross lin3e17_word lin3e17_abs lin3e17_ddj.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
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
  split; [rewrite wE_length in El; replace PE with (length u + 6)%nat by lia; lia|].
  destruct (reg_phi q hb w Hw Lw ltac:(lia)) as [E1 _]. rewrite Iw in E1.
  assert (Est : stOf q hb rho = s).
  { revert H2. unfold stOf, offR, rho, hb. cbn [isOdd levF].
    destruct (N.ltb_spec (LpN q) s); cbn [regN N.eqb Pos.eqb]; intro; lia. }
  rewrite Est in E1. rewrite (proj1 (phiFN_O q s)) in E1. rewrite E1.
  eapply evstep_progress_trans; [exact R|].
  pose proof (e17_ddj_iter hb u g l (N.of_nat n1) rr Hu HokE ltac:(lia) Hg) as R2.
  rewrite Nat2N.id in R2. rewrite <- EZ in R2.
  replace (N.to_nat nE) with (N.to_nat (N.of_nat n1 + 9)) by lia.
  replace PE with (length u + 6)%nat by lia.
  replace rhoE with (idx (wEof hb u)) by lia.
  exact R2.
Qed.
