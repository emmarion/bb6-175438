From BusyCoq Require BB62 Helper TM.
From L3 Require lin3m1_frame lin3m1_nfbal.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3m1_nfbal.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_comp lin3d25_train lin3d28_dd lin3d32_rho lin3d32_climb lin3d32_dd lin3d44_partial  lin3m2_ahalf lin3m2_child.
From Coq Require Import List Arith Lia ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Local Notation trainL := lin3m1_nfbal.trainL.
Lemma aendChk_blk P f q k wb rb u : aendChk P f q k = Some (wb, rb, u) -> blk (length wb) (Z.to_nat rb) = wb.
Proof.
  unfold aendChk. destruct (climbChk P f (hcZ q) (0, [])) as [[[Pt ft] [h w]]|]; [|discriminate].
  destruct (andb (Z.leb ft 2) (Z.eqb (ft mod 4) 2)); [|discriminate].
  unfold ddChk. destruct (contactChk Pt ft h w); [|discriminate].
  destruct (ddcontact (enc (2 :: h :: dg w ++ [0]))) as [Y|]; [|discriminate].
  destruct (iterC k Y tE) as [[[Y' T'] u']|]; [|discriminate].
  destruct T'; try discriminate.
  destruct (evenW Y') as [wb'|]; [|discriminate].
  destruct (rhoT wb') as [[rb' lb']|] eqn:Hr; [|discriminate].
  destruct (list_eq_dec rt_eq_dec Y' (enc (2 :: dg wb' ++ [0]))); [|discriminate].
  intro E. inversion E; subst wb' rb' u'. destruct (rhoT_spec wb rb lb' Hr) as (_ & _ & Hb). exact Hb.
Qed.
Lemma phiE_wb P f q k wb rb u : aendChk P f q k = Some (wb, rb, u) -> phiE (length wb) (Z.to_nat rb) = 2 :: dg wb ++ [0].
Proof. intro H. unfold phiE. rewrite (aendChk_blk P f q k wb rb u H). reflexivity. Qed.
Definition nBx (P : nat) (e : Z) (q : nat) (XB : list rt) (u : nat) : nat :=
  (2 + rl (enc (phiO P (fresh P))) + tlen t1 + Z.to_nat (Uout P + e) + length (trainL (hc q)) + 15 + 4 + u)
  - (rl XB + tlen tE).
Theorem aend_x P (e : Z) q wb rb u l K g r : 1 <= P -> (0 <= Uout P + e)%Z ->
  aendChk P (e + c1 P) q 2 = Some (wb, rb, u) ->
  cfgR (ls l K) 2 (enc (phiO P (fresh P)))
       (tc t1 *> [S0]^^(Z.to_nat (Uout P + e)) *> trainR (hc q) (Dd *> [S0]^^(4 + u + g) *> r)) -[tm]->+
  cfgR (ls l K) (nBx P e q (enc (2 :: dg wb ++ [0])) u) (enc (2 :: dg wb ++ [0])) (tc tE *> [S0]^^g *> r).
Proof.
  intros HP HU HA. rewrite <- (phiE_wb P _ q 2 wb rb u HA).
  destruct (aend_chk P e q 2 wb rb u HP HA) as (HC & Hneg & Hm & HD & _).
  rewrite hc_len in HD.
  destruct (aend_u P e (hc q) (length wb) (Z.to_nat rb) 2 u HP HU HC Hneg Hm ltac:(rewrite hc_len; exact HD))
    as (nB & Hrun).
  set (XB := enc (phiE (length wb) (Z.to_nat rb))).
  set (G := Z.to_nat (Uout P + e)).
  assert (R : forall l0 r0, cfgR (ls l0 []) 2 (enc (phiO P (fresh P)))
                 ((tc t1 ++ [S0]^^G ++ trainL (hc q) ++ Dd ++ [S0;S0;S0;S0] ++ [S0]^^u) *> r0) -[tm]->+
               cfgR (ls l0 []) nB XB (tc tE *> r0)).
  { intros l0 r0. pose proof (Hrun l0 [] 0 r0) as H. cbn [ls] in H |- *.
    rewrite lin3m1_nfbal.trainR_L, Nat.add_0_r, (zeros_add 4 u) in H. rewrite ?Str_app_assoc in H. rewrite ?(@Str_app_assoc Sym), ?(@Str_app_assoc sym). exact H. }
  pose proof (lin3m1_frame.cfgR_width_p tm [] [] 2 nB (enc (phiO P (fresh P))) XB
                (tc t1 ++ [S0]^^G ++ trainL (hc q) ++ Dd ++ [S0;S0;S0;S0] ++ [S0]^^u) (tc tE) R) as W.
  rewrite !length_app, !lin3m1_frame.lpow_len0, !len_flat in W. cbn [length Dd lin3m1_frame.Lc] in W.
  unfold tlen in *. change (@length Sym) with (@length sym) in *.
  replace (nBx P e q XB u) with nB by (unfold nBx, tlen; fold G; change (@length Sym) with (@length sym) in *; lia). apply Hrun.
Qed.
