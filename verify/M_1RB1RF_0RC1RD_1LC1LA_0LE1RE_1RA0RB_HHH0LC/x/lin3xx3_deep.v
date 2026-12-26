(* lin3xx3_deep (lin3xx3, 2026-12-25): lin3xv9_deep.deepFall, deep_numbers, deep_window after P - f drops, f any floor (there: P/2 drops).  Register only.
   Made by work/lin3xx3/gen2.py; only the number of drops and the floor changed. *)
From L3 Require lin3xx3_fit lin3xv9_deep.
From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi lin3xt9_core lin3exk_contact lin3e775_law lin3e525_tick lin3e767_cross.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3s3_ret lin3d25_train lin3d28_dd lin3s7_blk lin3e9_unit lin3e9_inv lin3e12_ret lin3e12_place lin3e17_law lin3e17_val lin3e20_zone lin3e20_asc.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e38_sz lin3e772_index lin3e774_residue lin3e774_clock lin3e774_land lin3e525_tick lin3e775_drop lin3e775_base lin3e775_seed lin3e775_clock lin3e775_law lin3e775_bill lin3e775_finish lin3e775_walk lin3xu2_seed lin3xu2_seek lin3xu2_fall.
From L3 Require Import lin3e777_clock lin3xu2_fall lin3xu2_core lin3xu9_res.
From L3 Require Import lin3e774_switch lin3e28_merge lin3e35_cst lin3e17_abs lin3e15_psi lin3e775_short lin3e774_tail.
Local Notation scale := lin3e774_residue.scale.
Local Notation marginSize := lin3e774_residue.marginSize.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.

From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3d25_train lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val.
From L3 Require Import lin3e774_switch lin3e35_hcr lin3e35_kap lin3e35_cst lin3e774_residue lin3e774_clock lin3e774_land lin3e775_drop lin3e775_base lin3e775_mark lin3e775_clock lin3e777_clock lin3xu2_seed.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3b2_rle lin3s3_ret lin3d25_comp lin3d25_train lin3d28_dd lin3m2_ahalf lin3m3_child lin3s7_blk lin3e9_unit lin3e9_inv lin3e12_ret lin3e12_place lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e17_ret lin3e20_zone lin3e20_asc lin3e24_end lin3e24_law lin3e108_end lin3d27_death.
From L3 Require Import lin3e774_switch lin3e772_res lin3e28_merge lin3e35_hcr lin3e35_kap lin3e35_cst lin3e38_sz lin3e774_residue lin3e774_clock lin3e774_land lin3e774_tail lin3e775_drop lin3e775_base lin3e775_clock lin3e775_short lin3e775_bill lin3e775_finish lin3e775_walk lin3e777_clock lin3e777_path lin3e777_bill lin3xu2_seed lin3xu2_seek.
Local Open Scope Z_scope.
From L3 Require Import lin3xu9_res lin3xu9_cast lin3xu9_mark.
From L3 Require Import lin3xu9_visit.
Local Notation deep_marks := lin3xv9_deep.deep_marks.
Definition deepFall P f x : Prop := let '(_,(q,_,T,_)):=cascadeH P (P-f-1)%nat x in T+8*Z.of_N (LpN q)+6+scale f<=0.
Theorem deep_numbers P f h x a b G : lin3xx3_fit.floorOK P f -> RegSz P -> (P mod 4=0)%nat -> (2<=h)%nat -> (h+(P-f)%nat<P)%nat -> fam good P h x -> highSlot P x a b G -> 512*scale P<15*chargeAt P x -> 0<=x<=9*scale P -> deepFall P f x ->
 let '(ws,(q,n,T,v)):=cascadeH P (P-f-1)%nat x in
 length (sixLabel P::ws)=(P-f)%nat /\ (f+1<=n<=P)%nat /\ (q+n=P+f)%nat /\ Forall (fun m=>scale f+2<=m<=64*(scale P*scale P)) (ws++[v]) /\
 scale f<= -T-8*Z.of_N (LpN q)-6<=64*(scale P*scale P) /\ (-T-8*Z.of_N (LpN q)-6) mod 4=2 /\ fellAll q T.
Proof.
 intros Fo R M4 H2 J W Sl Hi X0 Deep.
 pose proof (KR_R P R) as KE. pose proof (AP_R P R) as AE. pose proof (L_A P R) as LA. pose proof (n_A P R) as NA. pose proof (A_big P R) as Bg. pose proof (proj1 R) as P0. pose proof Fo as (_ & Fl1 & Fl2 & _). assert (Fl3:(2*f<=P)%nat) by (pose proof (Nat.div_mod P 2 ltac:(lia));lia). clear Fl2.
 change (4^Z.of_nat P) with (scale P) in *.
 pose proof (Nat.div_mod P 4 ltac:(lia)) as D4. pose proof (Nat.div_mod P 2 ltac:(lia)) as D2. pose proof (Nat.mod_upper_bound P 2 ltac:(lia)) as B2.
 assert (XX:1000000*scale P<=scale P*scale P) by (apply Z.mul_le_mono_nonneg_r;lia).
 pose proof (scale_pos f) as H0. pose proof (scale_mono f P ltac:(lia)) as Hf.
 pose proof (LpN_Z f) as Lh. fold (scale (S f)) in Lh. rewrite scaleS in Lh.
 pose proof (deep_marks P h x a b G (P-f-1)%nat (scale f+2) (64*(scale P*scale P)) H2 ltac:(lia) W Sl Hi ltac:(replace (P-S (P-f-1)%nat)%nat with f by lia;lia) ltac:(lia) ltac:(lia)) as V.
 unfold deepFall in Deep. destruct (cascadeH P (P-f-1)%nat x) as [ws [[[q n] T] v]]. destruct V as (F & St & (Ed & T4) & All).
 destruct F as (Len & _ & _ & N & Q & _). replace (S (P-f-1)%nat) with (P-f)%nat in * by lia. assert (Qe:(q+n=P+f)%nat) by lia.
 pose proof (LpN_Z q) as Lq. fold (scale (S q)) in Lq. rewrite scaleS in Lq. pose proof (scale_pos q) as Q0. pose proof (scale_pos n) as N0.
 assert (Nl:(f+1<=n)%nat).
 { destruct Ed as [->|Ed];[lia|]. rewrite scaleS in Ed. destruct (le_lt_dec (f+1) n) as [Y|Y];[exact Y|exfalso].
   assert (Mn:scale (S n)<=scale q) by (apply scale_mono;lia). rewrite scaleS in Mn. lia. }
 split;[exact Len|]. split;[lia|]. split;[exact Qe|]. split;[exact All|]. split;[split;[lia|]|split].
 - destruct Ed as [->|Ed].
   + destruct St as (_ & (_ & Tr) & _). replace (P-P)%nat with 0%nat in Tr by lia. change (scale 0) with 1 in Tr. pose proof (raise_nonneg (P-f)%nat P) as Rn. unfold lowStart,chargeAt in Tr. lia.
   + rewrite scaleS in Ed. pose proof (scale_mono n P ltac:(lia)). lia.
 - assert (Z4:exists c,T=4*c) by (exists (T/4);pose proof (Z.div_mod T 4 ltac:(lia));lia). destruct Z4 as (c & ->).
   replace (-(4*c)-8*Z.of_N (LpN q)-6) with (2+(-c-2*Z.of_N (LpN q)-2)*4) by ring. rewrite Z.mod_add by lia. reflexivity.
 - unfold fellAll. lia.
Qed.
(* where it fails *)
Theorem deep_window P f h x a b G : lin3xx3_fit.floorOK P f -> RegSz P -> (P mod 4=0)%nat -> (2<=h)%nat -> (h+(P-f)%nat<P)%nat -> fam good P h x -> highSlot P x a b G -> 512*scale P<15*chargeAt P x -> 0<=x<=9*scale P -> ~deepFall P f x ->
 exists t,(t<P)%nat /\ 8*scale (P-t)-160*scale (f+t)<scale t*(15*chargeAt P x-512*scale P)<8*scale (P-t)+15*scale f+50.
Proof.
 intros Fo R M4 H2 J W Sl Hi X0 Not.
 pose proof (KR_R P R) as KE. pose proof (L_A P R) as LA. pose proof (n_A P R) as NA. pose proof (A_big P R) as Bg. pose proof (proj1 R) as P0. pose proof Fo as (_ & Fl1 & Fl2 & _). assert (Fl3:(2*f<=P)%nat) by (pose proof (Nat.div_mod P 2 ltac:(lia));lia). clear Fl2. change (4^Z.of_nat P) with (scale P) in *.
 pose proof (Nat.div_mod P 2 ltac:(lia)) as D2. pose proof (Nat.mod_upper_bound P 2 ltac:(lia)) as B2.
 assert (XX:1000000*scale P<=scale P*scale P) by (apply Z.mul_le_mono_nonneg_r;lia).
 pose proof (scale_pos f) as H0. pose proof (scale_mono f P ltac:(lia)) as Hf.
 pose proof (LpN_Z f) as Lh. fold (scale (S f)) in Lh. rewrite scaleS in Lh.
 pose proof (scale_mono f (P-S (P-f-1)%nat) ltac:(lia)) as Hm. pose proof (LpN_Z (P-S (P-f-1)%nat)) as Lm. fold (scale (S (P-S (P-f-1)%nat))) in Lm. rewrite scaleS in Lm.
 pose proof (deep_marks P h x a b G (P-f-1)%nat (scale f+2) (64*(scale P*scale P)) H2 ltac:(lia) W Sl Hi ltac:(lia) ltac:(lia) ltac:(lia)) as V.
 unfold deepFall in Not. destruct (cascadeH P (P-f-1)%nat x) as [ws [[[q n] T] v]]. destruct V as (F & St & _).
 destruct F as (_ & _ & _ & N & Q & _). replace (S (P-f-1)%nat) with (P-f)%nat in * by lia. exists (P-n)%nat. split;[lia|].
 destruct St as (_ & (_ & E) & Ng & _). pose proof (raise_closed (P-f)%nat P ltac:(lia)) as A.
 replace (P-(P-n))%nat with n by lia. replace (f+(P-n))%nat with (P-n+f)%nat by lia.
 assert (S1:scale (S P-(P-f)%nat)=4*scale f).
 { rewrite <-scaleS. f_equal. lia. }
 pose proof (LpN_Z q) as Lq. fold (scale (S q)) in Lq. assert (Up:scale (P-n)*scale (S P-(P-f)%nat)=scale (S q)) by (rewrite <-scale_add;f_equal;lia).
 rewrite scale_add. unfold marginSize in Ng. pose proof (scale_pos (P-n)) as Y0.
 set (y:=scale (P-n)) in *. set (Rr:=raise P (P-f)%nat) in *. set (u:=scale (S P-(P-f)%nat)) in *. set (c:=chargeAt P x) in *. set (X:=scale P) in *. set (hh:=scale f) in *.
 rewrite scaleS in A. fold X in A. unfold lowStart in E. fold X c in E.
 assert (F1:15*T-8*scale n=y*(512*X-15*c)-40*(y*u)).
 { rewrite E. replace (15*(24*X-c+Rr)-8*X) with (512*X-15*c-40*u) by lia. ring. }
 assert (G0:y*u=4*(y*hh)) by (rewrite S1;ring). rewrite Up in F1,G0.
 replace (y*(512*X-15*c)) with (-(y*(15*c-512*X))) in F1 by ring. lia.
Qed.
