From L3 Require lin3e0_fastphi lin3e1b_fastphi2.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3m3_child lin3r13_psi lin3s7_blk.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e19_land lin3d31_child lin3s7_cells lin3e15_psi lin3r20_jumpc lin3e19_head lin3e272_landing lin3e12_unit2 lin3c2_coll lin3e19_chain lin3e19_step.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem cert_frozen1 P rho gbc c Yd (kr ur : nat) w h0 W0 :
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> 2 <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  NF w -> (exists v, w=v++[pC;pA] /\ okW (v++[pB;pDp])) -> length w=S P ->
  (Z.of_N (Tv w)-(4*Z.of_nat (S P)+8) = psi (FE (S P) tE) rho - Z.of_N (gbc-1))%Z ->
  (iterC kr (enc (2::dg w++[0;1])%nat) tE =
     Some (enc ((2 :: [N.to_nat h0]) ++ dg W0 ++ [0])%nat, tE, ur)) ->
  (h0 = 0 \/ h0 = 1) -> okW W0 -> fzl W0 = true -> length W0 = S P -> 1 <= valW W0 ->
  N.of_nat ur <= 6 * LpN P ->
  (exists cs fin sf, chainb (S P) (valW W0 + offO (S P) h0) (6 * LpN P - N.of_nat ur) (gapsN (P - 1) ++ [6]) cs fin =
                       Some ((2 * P + 3)%nat, sf, 4%nat) /\ sf <= 2 * LpN (2 * P + 3)) ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3).
Proof.
  intros HP Hr Hg Ed EY Hn (v & -> & Hok) Hl Eq Hhead Hh0 Hok0 Hf0 Hl0 Hv0 Hur (cs & fin & sf & Ec & Hsf).
  set (wJ:=v++[pB;pDp]) in *.
  assert (V:NF v) by exact (proj1 (proj1 (NF_app _ _) Hn)).
  assert (Len:length wJ=S P) by (unfold wJ;rewrite length_app;rewrite length_app in Hl;exact Hl).
  assert (HE : ESt (S P) wJ (valW wJ))
    by (unfold ESt; split; [exact Hok|]; split; [exact (fzl_fz v [pB] V ltac:(repeat constructor))|]; split; [exact Len|]; split; [lia|reflexivity]).
  destruct (ESt_facts _ _ _ HE) as (Hr' & Hphi & Val).
  assert (Epsi:(psi (FE (S P) tE) (valW wJ)=psi (FE (S P) tE) rho-Z.of_N (gbc-1))%Z).
  { rewrite Val. unfold wJ. rewrite nfrz_app,(nfrz_NF v V),Tv_app. rewrite Tv_app in Eq.
    change (Tv [pB;pDp]) with 32. change (Tv [pC;pA]) with 28 in Eq.
    change (nfrz [pB;pDp]) with 1. cbn [length] in Eq |- *. lia. }
  assert (HU : 1 <= gbc - N.of_nat 1%nat) by lia.
  destruct (land (FE (S P) tE) rho (valW wJ) (gbc - N.of_nat 1%nat) (or_introl eq_refl) Hr Hr' HU Epsi) as [Hle Hu].
  assert (HS0 : OSt (S P) h0 W0 (valW W0 + offO (S P) h0)).
  { unfold OSt. repeat split; try assumption. lia. }
  destruct (OSt_facts _ _ _ _ HS0) as (_ & _ & _ & _ & _ & Hphi0 & _).
  exists (rho - valW wJ, 1%nat, S kr, S P, valW W0 + offO (S P) h0, cs, fin), sf, (incOf cs fin (S kr) (rho - valW wJ)).
  split; [|exact Hsf].
  unfold childChk.
  assert (B1 : (Nat.leb 2 P && (rho - valW wJ <=? rho) && (rho <=? LpN (S P) - 1) && Nat.leb 1%nat 3 &&
                (usedFN (FE (S P) tE) rho (rho - valW wJ) + N.of_nat 1%nat =? gbc))%bool = true).
  { rewrite Hu. repeat (apply andb_true_intro; split);
      [apply Nat.leb_le; lia | apply N.leb_le; lia | apply N.leb_le; lia | apply Nat.leb_le; lia | apply N.eqb_eq; lia]. }
  rewrite B1, Ed, EY. replace (rho - (rho - valW wJ)) with (valW wJ) by lia.
  rewrite Hphi. change (enc (2 :: dg wJ ++ [0])%nat) with (Tp :: T1 :: enc (dg wJ ++ [0])%nat).
  unfold wJ. rewrite (frozen_sweep v V).
  assert (HF : Forall (le 2) (2::3::4::3::stk (dg v)++[3])%nat).
  { do 4 (constructor;[lia|]). apply Forall_app. split;[apply stk_ge2|repeat constructor]. }
  rewrite (forallb_le2 _ HF).
  cbn [iterC]. rewrite (frozen_turn v V),Hhead.
  rewrite Hphi0. destruct Hh0 as [-> | ->]; cbn [N.to_nat Pos.to_nat Pos.iter_op Nat.add app]; rewrite rts_eqb_refl;
    (assert (B2 : (N.of_nat ur <=? 6 * LpN P) = true) by (apply N.leb_le; exact Hur)); rewrite B2; cbn [andb];
    rewrite Ec; reflexivity.
Qed.
