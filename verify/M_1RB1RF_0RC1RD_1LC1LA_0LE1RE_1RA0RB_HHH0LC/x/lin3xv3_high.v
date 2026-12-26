From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3b2_rle lin3s3_ret lin3d25_train lin3d28_dd lin3e15_psi lin3s7_blk lin3e9_unit lin3e9_inv lin3e12_ret lin3e17_val lin3e17_word lin3e17_law lin3e17_ret lin3m2_ahalf lin3t_round lin3e20_asc lin3e22_aend lin3e24_end lin3e24_law lin3e24_coord lin3e35_hcr lin3e35_kap lin3e35_wok lin3e35_cst lin3e28_merge lin3e40_w4 lin3e525_tick lin3e767_cross.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e774_residue lin3e774_clock lin3e774_switch lin3e772_res lin3e775_bill lin3e775_short lin3e775_end lin3e775_finish lin3e775_walk lin3e775_drop lin3e775_base lin3v04_land lin3v04_base lin3e108_end lin3e772_index lin3xd9_head lin3xd9_merge.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.
From L3 Require Import lin3e93_sweep lin3e223_place lin3e774_land lin3e775_seed lin3e775_clock lin3e38_sz lin3xu2_seed lin3xu2_fall lin3xu2_core lin3xu9_res lin3xu9_cast lin3xu9_mark lin3xu9_visit lin3xu9_price.
From L3 Require lin3xu9_lift lin3xu9_route lin3e707_token lin3e9_ret lin3e93_sweep lin3e223_place lin3e20_zone.
Local Notation scale := lin3e774_residue.scale.
From L3 Require Import lin3xu9_high lin3xv3_num lin3xv3_price.
(* lin3xv3_high (gen_drops.py after lin3xu9_high): the cascade in front of a lean closing gap with only 256 X^2 cells behind the train (CrossFour).  ROUTE-FREE, no register, no old base. *)

Theorem high_dropsR ka d s n G i (w:nat) R :
 let P:=PK ka in let q:=(P-1)%nat in let x:=UKg P-d in
 (3<=ka)%nat -> x mod mZ (hK ka)=clK ka -> 32*scale P+64*Z.of_nat P+1000<=chargeAt P x -> 2*chargeAt P x<=69*scale P -> (i<=2)%nat -> onStrip P (S i) x ->
 (s<=2*LpN (S P))%N -> (bOf (S P) s<=G)%N -> UKg P-Z.of_N (G-bOf (S P) s)=d ->
 LandP q (Z.to_N (UKg q-d)) -> 0<=UKg q-d -> gapSizeR ka w ->
 exists vs g p rest Rt blk,
 length vs=S i /\ dropsRearR ka vs g p rest Rt R /\ ge2 blk /\
 lin3e9_ret.gapsR blk ([S0]^^(N.to_nat g) *> den Rt 0inf)=[S0]^^(N.to_nat (6*LpN P)) *> den (lin3e20_zone.trailRuns (vs++[g]) Rt) 0inf /\
 forall l0 Bs,Arr l0 Bs P s n G (trailR [(6*LpN P)%N] (trainR (map N.to_nat (dtsN P)) (Dd *> [S0]^^w *> den R 0inf))) -[tm]->+
  Walk l0 (blk++(6+3*s+n)%N::Bs) (g+2)%N Rt.
Proof.
 intros P q x K Mod Lo Up I2 Str Hs Hb Hd HL Hr0 [W W4].
 destruct (first_high ka d s n G K Lo Up Hs Hb Hd HL Hr0) as (a & b & Slot & Go).
 fold P in Slot,Go. fold q in Go. fold x in Slot.
 pose proof (regP ka K) as Rg. fold P in Rg. pose proof (proj1 Rg) as Big.
 pose proof (n_A P Rg) as NA. pose proof (A_big P Rg) as AB. pose proof (L_A P Rg) as LA. fold (scale P) in NA,AB,LA. pose proof (KR_R P Rg) as EK.
 pose proof (scale_pos P) as Xp. destruct (lin3xu9_lift.drops_h ka K) as [H2 H4]. fold P in H4. set (h:=hK ka) in *.
 assert (Pe:P=(2*P0K ka+2)%nat) by reflexivity.
 assert (Eo:p4 (P0K ka)=scale (P0K ka)) by apply p4_eq. assert (Ep:p4 P=scale P) by apply p4_eq. fold P in W. rewrite Ep in W.
 pose proof (scale_mono (P0K ka) (P-S i) ltac:(lia)) as Lm. pose proof (LpN_Z (P-S i)) as Lz. fold (scale (S (P-S i))) in Lz. rewrite scaleS in Lz.
 pose proof (scale_mono (P0K ka) P ltac:(lia)) as Lm2.
 pose proof (high_visit goodE res_goodE P h x a b (6*LpN P-4)%N i (p4 (P0K ka)+2) (64*p4 P) H2 ltac:(lia) (lin3xu9_lift.fam_base ka x K Mod) Slot Str) as Vis.
 assert (C:4*x=chargeAt P x-12*Z.of_nat P-16) by (unfold chargeAt;lia).
 specialize (Vis ltac:(lia) ltac:(rewrite Ep;lia) ltac:(rewrite Ep;lia)).
 destruct (cascadeH P i x) as [ws [[[q1 n1] T] v]]. destruct Vis as (Fl & Ch & (Nl & T8 & Tm & Mk)).
 pose proof (run_small P x i _ _ _ _ _ ltac:(lia) Str Fl T8) as Tn2. destruct Fl as (Lw & W6 & V6 & Hn & Sum & Tn & _). cbn [length] in Lw. pose proof (lin3xu9_lift.upper_square ka K) as Upq. fold P in Upq.
 destruct (drop_walkR ka _ (S i) ws q1 n1 T v w R ltac:(fold P;lia) ltac:(fold P;lia) Hn Nl ltac:(unfold lin3e774_residue.marginSize in Tn;lia) T8 Tm V6 Upq ltac:(fold P;lia) ltac:(fold P;lia) Tn2 ltac:(lia) W W4 Ch)
   as (g & p & rest & Rt & Pj & Bg & Rg0 & HR & Wp & Run). fold P in Pj.
 pose proof (Forall_inv W6) as S6. pose proof (Forall_inv_tail W6) as W6'.
 assert (Mk':Forall (fun m=>p4 (P0K ka)+2<=m<=64*p4 P) ((sixLabel P::ws)++[v])).
 { cbn [app]. constructor;[unfold sixLabel;rewrite Ep;lia|exact Mk]. }
 destruct (marker_trail ka (p4 (P0K ka)) (sixLabel P::ws) v g Rt V6 W6 Mk' ltac:(lia)) as (hd & vs & Eh & Lv & Bv & Gap).
 cbn [List.hd] in Eh.
 assert (E6:hd=(6*LpN P)%N) by (rewrite Eh;unfold sixLabel;lia). clear Eh. rewrite E6 in Gap,Bv. clear E6 hd.
 inversion Bv as [|? ? Bh Bvs]; clear Bv.
 exists vs. exists g. exists p. exists rest. exists Rt. exists (Z.to_N v::leftOf (sixLabel P::ws)).
 split;[rewrite Lv;cbn [length];lia|]. split.
 { unfold dropsRearR. fold P. split;[rewrite Lv;cbn [length];lia|]. split;[lia|]. split;[exact Bvs|]. split;[exact Bg|]. split;[exact Rg0|]. exact (conj HR Wp). }
 split.
 { constructor;[lia|]. unfold leftOf. apply Forall_rev,Forall_map. revert W6. apply Forall_impl. intros z Hz. lia. }
 split;[exact Gap|]. intros l0 Bs.
 eapply evstep_progress_trans;[exact (Go l0 Bs _)|].
 pose proof (Run (ls l0 (btoks ((6*LpN P+2)%N::(6+3*s+n)%N::Bs)))) as Run'. unfold Walk in *.
 match goal with |- _ -[tm]->+ ?X => match type of Run' with _ -[tm]->+ ?Y => replace X with Y;[exact Run'|] end end.
 f_equal. unfold leftOf. cbn [map rev]. replace (Z.to_N (sixLabel P)) with (6*LpN P+2)%N by (unfold sixLabel;lia).
 rewrite <-app_comm_cons,<-app_assoc. cbn [app]. rewrite app_comm_cons,btoks_app,ls_app3. reflexivity.
Qed.
