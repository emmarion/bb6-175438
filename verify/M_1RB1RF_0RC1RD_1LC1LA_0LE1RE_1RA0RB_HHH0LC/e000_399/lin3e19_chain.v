From L3 Require lin3e1b_fastphi2 lin3s_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3d31_child lin3m3_child lin3r13_psi lin3s7_blk lin3s7_cells lin3r20_jumpc lin3e0_fastphi lin3e16_child lin3e19_land lin3e19_head lin3e19_step.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Fixpoint ChOK (P : nat) (h : N) (wb : list ps) (G : N) (Hs : list N) : Prop :=
  match Hs with
  | H :: Hs' => exists h' w', NF w' /\ okW w' /\ length w' = P /\ (h' = 0 \/ h' = 1) /\ 3 <= G /\
        Tv w' + hvO P h' + G + 4 * nfrz wb = Tv wb + hvO P h + 2 /\ ChOK (S P) h' (w' ++ [pDp]) H Hs'
  | [] => G = 6 /\ exists u, NF u /\ wb = u ++ [pB; pD; pDp]
  end.
Theorem chain_ex Hs : forall P h wb s G, OSt P h wb s -> ChOK P h wb G Hs ->
  exists cs fin sf, chainb P s G Hs cs fin = Some ((P + length Hs + 2)%nat, sf, 4%nat) /\
                    sf <= 2 * LpN (P + length Hs + 2).
Proof.
  induction Hs as [|H Hs IH]; intros P h wb s G HS HC.
  - destruct HC as (-> & u & Hu & ->).
    destruct (finalb_ex P s h u HS Hu) as [F HSf].
    destruct (OSt_facts _ _ _ _ HSf) as (Hsf & _).
    exists (@nil step), (1, 2%nat, 3%nat, S (S P), valW (u ++ [pC; pA; pC; pA; pDp]) + offO (S (S P)) h),
      (valW (u ++ [pC; pA; pC; pA; pDp]) + offO (S (S P)) h).
    cbn [length chainb]. replace (P + 0 + 2)%nat with (S (S P)) by lia. split; [exact F | exact Hsf].
  - destruct HC as (h' & w' & Hn & Hok & Hl & Hh & HG & E & HC').
    destruct (stepb_ex P s h wb G H h' w' HS Hn Hok Hl Hh HG E) as [St HS2].
    destruct (IH _ _ _ _ _ HS2 HC') as (cs & fin & sf & Ec & Hsf).
    exists ((s - (valW w' + offO P h'), 2%nat, 0%nat, S P, valW (w' ++ [pDp]) + offO (S P) h') :: cs), fin, sf.
    cbn [length chainb]. rewrite St.
    replace (P + S (length Hs) + 2)%nat with (S P + length Hs + 2)%nat by lia. split; [exact Ec | exact Hsf].
Qed.
Lemma forallb_le2 l : Forall (le 2) l -> forallb (Nat.leb 2) l = true.
Proof. intro H. apply forallb_forall. rewrite Forall_forall in H. intros x Hx. apply Nat.leb_le. exact (H x Hx). Qed.
Theorem cert_ex P rho gbc c Yd x v :
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> 1 <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  NF (x :: v) -> okW (x :: v) -> length (x :: v) = S P ->
  (psi (FE (S P) tE) (valW (x :: v)) = psi (FE (S P) tE) rho - Z.of_N gbc)%Z ->
  okW (rpf fK (plo x) v) ->
  ChOK (S P) (N.of_nat (phi_ x)) (rpf fK (plo x) v) (6 * LpN P - 4 * N.of_nat (lastb (plo x) v)) (gapsN (P - 1) ++ [6]) ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3).
Proof.
  intros HP Hr Hg Ed EY Hn Hok Hl Epsi Hok0 HC.
  set (wJ := x :: v) in *. set (W0 := rpf fK (plo x) v) in *. set (k := lastb (plo x) v) in *.
  set (h0 := N.of_nat (phi_ x)) in *.
  assert (HE : ESt (S P) wJ (valW wJ))
    by (unfold ESt; split; [exact Hok|]; split; [apply fzl_NF; exact Hn|]; split; [exact Hl|]; split; [lia|reflexivity]).
  destruct (ESt_facts _ _ _ HE) as (Hr' & Hphi & _).
  destruct (land (FE (S P) tE) rho (valW wJ) gbc (or_introl eq_refl) Hr Hr' Hg Epsi) as [Hle Hu].
  assert (Hh0 : h0 = 0 \/ h0 = 1) by (unfold h0; destruct x; cbn; auto).
  assert (Hl0 : length W0 = S P) by (unfold W0; rewrite rpf_length; unfold wJ in Hl; cbn [length] in Hl; lia).
  pose proof (OSt_NF (S P) h0 W0 (NF_fK v (plo x)) Hok0 Hl0 ltac:(lia) Hh0) as HS0.
  destruct (OSt_facts _ _ _ _ HS0) as (_ & _ & _ & _ & _ & Hphi0 & _).
  destruct (chain_ex _ _ _ _ _ _ HS0 HC) as (cs & fin & sf & Ec & Hsf).
  rewrite length_app, gapsN_len in Ec, Hsf. cbn [length] in Ec, Hsf.
  replace (S P + (P - 1 + 1) + 2)%nat with (2 * P + 3)%nat in Ec, Hsf by lia.
  destruct (head_round x v Hn) as (_ & Hit & Hk). fold k W0 in Hit, Hk. change (x :: v) with wJ in Hit.
  exists (rho - valW wJ, 0%nat, k, S P, valW W0 + offO (S P) h0, cs, fin), sf, (incOf cs fin k (rho - valW wJ)).
  split; [|exact Hsf].
  unfold childChk.
  assert (B1 : (Nat.leb 2 P && (rho - valW wJ <=? rho) && (rho <=? LpN (S P) - 1) && Nat.leb 0 3 &&
                (usedFN (FE (S P) tE) rho (rho - valW wJ) + N.of_nat 0 =? gbc))%bool = true).
  { rewrite Hu. repeat (apply andb_true_intro; split); try reflexivity;
      [apply Nat.leb_le; lia | apply N.leb_le; lia | apply N.leb_le; lia | apply N.eqb_eq; cbn; lia]. }
  rewrite B1, Ed, EY. replace (rho - (rho - valW wJ)) with (valW wJ) by lia.
  rewrite Hphi. change (enc (2 :: dg wJ ++ [0])%nat) with (Tp :: T1 :: enc (dg wJ ++ [0])%nat).
  assert (Eps : exists s K, lin3s_frame.psweep [3%nat] (enc (dg wJ ++ [0])%nat) = Some (2 :: s :: K)%nat).
  { rewrite psweep_01 by (apply Forall_app; split; [apply dg_le1; exact Hn | repeat constructor]).
    rewrite stk_snoc. unfold wJ. cbn [dg]. rewrite pdig_hl. cbn [app].
    change (phi_ x :: plo x :: dg v) with ([phi_ x] ++ (plo x :: dg v)).
    destruct (stk ([phi_ x] ++ plo x :: dg v)) as [|s K] eqn:E.
    - unfold stk in E. rewrite map_app, rev_app_distr in E. cbn [map rev] in E.
      apply app_eq_nil in E as [_ E]. discriminate.
    - exists s, (K ++ [3%nat]). reflexivity. }
  destruct Eps as (s & K & Eps). rewrite Eps.
  destruct (resume0 wJ s K Hn Eps) as [HF Ew]. rewrite (forallb_le2 _ HF), Ew, Hit.
  rewrite Hphi0. unfold h0. rewrite Nat2N.id. cbn [app]. rewrite rts_eqb_refl.
  assert (B2 : (N.of_nat (4 * k) <=? 6 * LpN P) = true).
  { apply N.leb_le. pose proof (LpN_pos P). lia. }
  rewrite B2. cbn [andb].
  replace (6 * LpN P - N.of_nat (4 * k)) with (6 * LpN P - 4 * N.of_nat k) by lia.
  fold h0. rewrite Ec. reflexivity.
Qed.
