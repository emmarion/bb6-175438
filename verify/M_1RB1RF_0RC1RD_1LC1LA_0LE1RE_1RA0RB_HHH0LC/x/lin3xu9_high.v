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
(* lin3xu9_high: THE CASCADE IN FRONT OF A LEAN CLOSING GAP (a CrossTwo stop in the six-gap; X = 4^PK, A = the merge's deficit two indices on, 32 X < A).  ROUTE-FREE, from Arr to Walk.
   first_high : the climber drops the marker of the closing gap and stands behind the surviving marker 6 L_P + 2: `highSlot`.
   high_drops : on strip j = S i the walk leaves the lean head 6 L_P, then i+1 dropped markers, a gap and the word WOv(p+1), p + i + 1 = 2 PK + 2 (dropsRear).
   Mentions no margin / rOK / commonT. *)
Theorem first_high ka d s n G :
 let P:=PK ka in let q:=(P-1)%nat in let x:=UKg P-d in
 (3<=ka)%nat -> 32*scale P+64*Z.of_nat P+1000<=chargeAt P x -> 2*chargeAt P x<=69*scale P ->
 (s<=2*LpN (S P))%N -> (bOf (S P) s<=G)%N -> UKg P-Z.of_N (G-bOf (S P) s)=d ->
 LandP q (Z.to_N (UKg q-d)) -> 0<=UKg q-d ->
 exists a b,highSlot P x a b (6*LpN P-4) /\
 forall l0 Bs rr,Arr l0 Bs P s n G (trailR [(6*LpN P)%N] (trainR (map N.to_nat (dtsN P)) rr)) -[tm]->*
  pos q a b (6*LpN P-4) P (ls l0 (btoks ((6*LpN P+2)%N::(6+3*s+n)%N::Bs))) rr.
Proof.
 intros P q x K Lo Up Hs Hb Hd HL Hr0.
 destruct (scaleP ka K) as (r & R & H & H3 & B). fold P in R,H,H3.
 assert (Q:q=r) by (unfold q;lia). clearbody q. subst r.
 pose proof (LpN_ge5 P ltac:(lia)) as L5.
 (* first descent, contact marker *)
 assert (Hge:(4096<=6*LpN P)%N).
 { pose proof (pow4_L P) as E. fold (scale (S P)) in E.
   assert (scale 9<=scale (S P)) by (unfold scale;apply Z.pow_le_mono_r;lia).
   change (scale 9) with 262144 in *. lia. }
 set (g0:=(G-bOf (S P) s)%N) in *.
 assert (Eg:Z.of_N g0=UKg (S q)-d) by (rewrite <-R;lia).
 destruct (fresh_gap q g0 d ltac:(lia) Eg ltac:(lia)) as [Hb1 Er].
 set (f:=freshN (S q)) in *.
 assert (Er':(g0-bOf (S q) f)%N=Z.to_N (UKg q-d)) by lia.
 rewrite <-Er' in HL.
 pose proof (fun l rr => e9_unit q ltac:(lia) f 2 g0 (6*LpN P) l rr (fresh_le (S q)) Hb1 HL Hge) as U. cbv zeta in U.
 set (rr0:=(g0-bOf (S q) f)%N) in *.
 destruct (U 0inf 0inf) as (Hs' & _ & EU & EO & _).
 set (s':=exS q rr0) in *. set (n':=exN q rr0) in *.
 pose proof (KR_UKg q ltac:(lia)) as EKR. pose proof (KR_KU q ltac:(lia)) as EKU.
 set (G2:=(6*LpN P-4)%N).
 set (rr1:=0) in *.
 assert (EA:lowAim q s' G2=lowStart P x+2*scale (S P)).
 { pose proof (regP ka K) as Rg. fold P in Rg. pose proof (UKg_C P) as UC. rewrite (UoN_R P Rg),(KdC_R P Rg) in UC.
   pose proof (UKg_gen q ltac:(lia)) as UK0. change (lin3e9_inv.kap q) with (kapG 3 q) in UK0. pose proof (KR_R P Rg) as KP.
   pose proof (LpN_Z P) as LP. fold (scale (S P)) in LP. rewrite scaleS in LP. pose proof (LpN_S q) as LS. rewrite <-R in LS.
   unfold lowAim,lowStart,chargeAt. rewrite (low_correction q ltac:(lia)),(scaleS P). unfold x,G2. lia. }
 exists s',n'. split.
 - unfold highSlot. replace (P-1)%nat with q by lia. split;[lia|]. split;[rewrite R;exact Hs'|]. split;[unfold lowStart;rewrite scaleS;pose proof (scale_pos P);lia|]. split;[exact EA|].
   unfold label. unfold x. pose proof (KR_KU q ltac:(lia)). pose proof (KR_UKg P ltac:(lia)). rewrite R in *. lia.
 - intros l0 Bs rr.
 (* the path *)
 pose proof (flevel_bOf (S P) s G ltac:(lia) Hb) as Ef.
 destruct (lin3s3_fdesc.flevel_spec (S P) t1 s G _ (ls l0 (btoks Bs)) (N.to_nat n)
   (trailR [(6*LpN P)%N] (trainR (map N.to_nat (dtsN P)) rr))
   (or_intror eq_refl) ltac:(lia) Hs Ef) as (_ & R1).
 unfold Arr. eapply evstep_trans;[exact R1|]. clear R1.
 fold g0. replace (S P-1)%nat with (S q) by lia.
 pose proof (U (ls (ls l0 (btoks Bs)) [2;6+3*N.to_nat s+N.to_nat n]%nat)
   (trainR (map N.to_nat (dtsN P)) rr)) as (_ & _ & _ & _ & R2).
 cbn [trailR].
 replace (2 * Lp (S q) - 2)%nat with (N.to_nat f) by (unfold f,freshN;rewrite Nat2N.id;reflexivity).
 eapply evstep_trans;[exact R2|]. clear R2.
 replace (6+3*N.to_nat f+N.to_nat 2)%nat with (N.to_nat (6*LpN P+2)).
 2:{ pose proof (fresh_block (S q)) as F. fold f in F. rewrite <-R in F. rewrite LpN_eq. lia. }
 set (l1:=ls (ls (ls l0 (btoks Bs)) _) _).
 assert (El:l1=ls l0 (btoks ((6*LpN P+2)%N::(6+3*s+n)%N::Bs))).
 { unfold l1. rewrite !btoks_cons,!ls_app3. replace (N.to_nat (6+3*s+n)) with (6+3*N.to_nat s+N.to_nat n)%nat by lia. reflexivity. }
 rewrite El. unfold pos. exact (evstep_refl _ _).
Qed.
Theorem high_drops ka d s n G i (w:nat) R :
 let P:=PK ka in let q:=(P-1)%nat in let x:=UKg P-d in
 (3<=ka)%nat -> x mod mZ (hK ka)=clK ka -> 32*scale P+64*Z.of_nat P+1000<=chargeAt P x -> 2*chargeAt P x<=69*scale P -> (i<=2)%nat -> onStrip P (S i) x ->
 (s<=2*LpN (S P))%N -> (bOf (S P) s<=G)%N -> UKg P-Z.of_N (G-bOf (S P) s)=d ->
 LandP q (Z.to_N (UKg q-d)) -> 0<=UKg q-d -> lin3xu9_lift.gapSize ka w ->
 exists vs g p rest Rt blk,
 length vs=S i /\ lin3xu9_route.dropsRear ka vs g p rest Rt R /\ ge2 blk /\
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
 assert (Eo:p4 (P0K ka)=scale (P0K ka)) by apply p4_eq. assert (Ep:p4 P=scale P) by apply p4_eq.
 pose proof (scale_mono (P0K ka) (P-S i) ltac:(lia)) as Lm. pose proof (LpN_Z (P-S i)) as Lz. fold (scale (S (P-S i))) in Lz. rewrite scaleS in Lz.
 pose proof (scale_mono (P0K ka) P ltac:(lia)) as Lm2.
 pose proof (high_visit goodE res_goodE P h x a b (6*LpN P-4)%N i (p4 (P0K ka)+2) (64*p4 P) H2 ltac:(lia) (lin3xu9_lift.fam_base ka x K Mod) Slot Str) as Vis.
 assert (C:4*x=chargeAt P x-12*Z.of_nat P-16) by (unfold chargeAt;lia).
 specialize (Vis ltac:(lia) ltac:(rewrite Ep;lia) ltac:(rewrite Ep;lia)).
 destruct (cascadeH P i x) as [ws [[[q1 n1] T] v]]. destruct Vis as (Fl & Ch & (Nl & T8 & Tm & Mk)).
 destruct Fl as (Lw & W6 & V6 & Hn & Sum & Tn & _). cbn [length] in Lw. pose proof (lin3xu9_lift.upper_square ka K) as Upq. fold P in Upq.
 destruct (drop_walk ka _ (S i) ws q1 n1 T v w R ltac:(fold P;lia) ltac:(fold P;lia) Hn Nl ltac:(unfold lin3e774_residue.marginSize in Tn;lia) T8 Tm V6 Upq ltac:(fold P;lia) ltac:(fold P;lia) W W4 Ch)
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
 { unfold lin3xu9_route.dropsRear. fold P. split;[rewrite Lv;cbn [length];lia|]. split;[lia|]. split;[exact Bvs|]. split;[exact Bg|]. split;[exact Rg0|]. exact (conj HR Wp). }
 split.
 { constructor;[lia|]. unfold leftOf. apply Forall_rev,Forall_map. revert W6. apply Forall_impl. intros z Hz. lia. }
 split;[exact Gap|]. intros l0 Bs.
 eapply evstep_progress_trans;[exact (Go l0 Bs _)|].
 pose proof (Run (ls l0 (btoks ((6*LpN P+2)%N::(6+3*s+n)%N::Bs)))) as Run'. unfold Walk in *.
 match goal with |- _ -[tm]->+ ?X => match type of Run' with _ -[tm]->+ ?Y => replace X with Y;[exact Run'|] end end.
 f_equal. unfold leftOf. cbn [map rev]. replace (Z.to_N (sixLabel P)) with (6*LpN P+2)%N by (unfold sixLabel;lia).
 rewrite <-app_comm_cons,<-app_assoc. cbn [app]. rewrite app_comm_cons,btoks_app,ls_app3. reflexivity.
Qed.
