From BusyCoq Require BB62 Helper TM.
From L3 Require lin3c1_entry lin3d0_closure lin3e108_end lin3e136_d1 lin3s_shed lin3w_wipe.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_comp lin3d25_train lin3d26_walk lin3d27_death lin3d40_hp lin3m1_shed lin3s7_blk lin3e12_place lin3e82_word lin3e136_gap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3d14_kappa lin3d18_frame lin3e101_hand lin3e51_vb lin3d26_debris.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma spent P Y N g l r :
 2<=P -> Tp::T1::Y=enc (phiO P (2*Lp P-2)) ->
 N+rl (Tp::T1::Y)=8*Lp P+4*P+9 ->
 CBr (base l 2) [3] Y (tc t1 *> [S0]^^(N+g) *> r) -[tm]->*
 cfgR l (6*Lp P-7) (enc (phiO P 0)) (tc t1 *> [S0]^^(Z.to_nat (Kd P)+g) *> r).
Proof.
 intros HP EY HN. pose proof (lin3c1_entry.Lp_ge5 P ltac:(lia)) as HL.
 destruct (UO_step P t1 (2*Lp P-2) (or_intror eq_refl) ltac:(lia)) as (c & E & _ & C).
 rewrite <- EY in C.
 destruct (W0_facts P ltac:(lia)) as (_ & HL0 & _ & EP0 & _).
 assert (Ecl : rl (enc (phiO P (2 * Lp P - 2))) = 6 * P + N.to_nat (cellsW (W0 P)) + 11).
 { assert (EP0' : regP [0] (W0 P) = enc (phiO P (2 * Lp P - 2))) by (rewrite EP0; reflexivity).
   rewrite <- EP0', (rl_regP [0] (W0 P) eq_refl), HL0. cbn [hc]. lia. }
 rewrite EY,Ecl in HN.
 pose proof (lin3e136_d1.UKg_W0 P ltac:(lia)) as K. unfold lin3e108_end.UKg,Uout in K.
 destruct (jump_UO P (2*Lp P-2-1) 0 (Z.to_nat (Kd P)+g) l 2 r ltac:(lia) ltac:(lia))
    as (D & F & R).
 rewrite UO_zero in F. pose proof (Kd_nonneg P).
 replace (N+g) with (c+(D+(Z.to_nat (Kd P)+g))) by lia. rewrite zeros_add.
 eapply evstep_trans;[exact (lin3c1_entry.after_gadget (base l 2) Y t1 _ t1 c _ C)|].
 replace (6*Lp P-7) with (3*(2*Lp P-2-1-0)+2) by lia. exact R.
Qed.
Lemma shed_short p l n g r : 1<=p ->
 cfgR l n (enc (phiO (S p) 0)) (tc t1 *> [S0]^^(Z.to_nat (Kd (S p))+g) *> r) -[tm]->+
 lin3w_wipe.CHr l (dstk ((3+n)::Mdeath p 2)) (repeat Tp 7) (Ddeath *> [S0]^^g *> r).
Proof.
 intro H. pose proof (Kd_nonneg p).
 assert (HK:(Kd (S p)=Kturn p+Kd p)%Z) by (destruct p;[lia|reflexivity]).
 pose proof (UO_nonneg p t1 (2*Lp p-2) (or_intror eq_refl) ltac:(lia)) as O. fold (Uout p) in O.
 set (G:=Z.to_nat (Uout p+Kd p)+g).
 destruct (shed_margin p t1 G l n r (or_intror eq_refl) H) as (c & J & C).
 assert (E:(Z.of_nat c=Kturn p-Uout p)%Z) by (unfold Uout,UO,Kturn,muZ in *;lia).
 replace (Z.to_nat (Kd (S p))+g) with (c+G) by (unfold G;lia).
 destruct (death_casc_exact p H (lin3s_shed.shed_base l (3+n)) 2 G r ltac:(unfold G;lia))
  as (b & F & R). replace b with g in R by (unfold G in F;lia).
 rewrite shed_base_ls, CHr_ls in R.
 exact (progress_trans _ _ _ _ J R).
Qed.
Lemma fw_back D m : D<>[] ->
 fw (stk D) (repeat Tp (S m)) = enc (inc_head D) ++ repeat Tp m.
Proof.
 intros A. unfold fw. apply lin3d0_closure.fw_walk.
 rewrite walk_stk by (try exact A;reflexivity). reflexivity.
Qed.
Definition back1 p g r := trainR (dtr p) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^g *> r).
Lemma stack1 P Y N g D l m r :
 2<=P -> Tp::T1::Y=enc (phiO P (2*Lp P-2)) ->
 N+rl (Tp::T1::Y)=8*Lp P+4*P+9 -> D<>[] ->
 CBr (base l m) (stk (D++[0])) [] ([S1] *> rs (T1::Y) ([S1] *> [S0]^^(N+g) *> r)) -[tm]->*
 cfgR l m (enc (inc_head D)) ([S0]^^(6*Lp P-3) *> back1 P g r).
Proof.
 intros HP EY HN HD. rewrite stk_snoc. change (0+2) with 2.
 eapply evstep_trans;[apply wake1_r|].
 eapply evstep_trans;[exact (spent P Y N g _ r HP EY HN)|].
 destruct P as [|p]; [lia|].
 eapply evstep_trans;[apply progress_evstep;apply shed_short;lia|].
 rewrite CHr_ls. rewrite <- (app_nil_r (stk D)).
 assert (K:Forall (le 2) (stk D)).
 { unfold stk. apply Forall_rev,Forall_forall. intros x Hx. apply in_map_iff in Hx.
   destruct Hx as (y & <- & _). lia. }
 eapply evstep_trans;[exact (walk_top_dstk_x [] _ _ _ [] _ _ _ (Forall_nil _) K startsPO_7)|].
 rewrite (fw_back _ _ HD). change (tl0 (fw [] (repeat Tp 7))) with (repeat Tp 6).
 rewrite rs_app, !rs_rep, zeros_r.
 pose proof (lin3c1_entry.Lp_ge5 (S p) ltac:(lia)).
 replace (S (3+(6*Lp (S p)-7))) with (6*Lp (S p)-3) by lia.
 unfold back1,dtr. destruct p; [lia|]. apply evstep_refl.
Qed.
