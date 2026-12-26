(* lin3xv9_deep (lin3xv9, 2026-12-25): THE CASCADE BELOW THE LIMIT 512 X.  When 15 A > 512 X no strip holds the register: after any number of drops it falls as a whole train of its own size (lin3xu2_core.placeH, `fellAll`).
   deepFall P x : after P/2 drops the value lies below the cost of the train by at least 4^(P/2).  deep_numbers: every marker, the last gap and the size of the older train as the next pass asks.
   deep_window: deepFall fails only in windows: 8 * 4^n - 160 * 4^(P/2 + t) < 4^t (15 A - 512 X) < 8 * 4^n + 15 * 4^(P/2) + 50, t = P - n.  Register only: no level, no route. *)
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
Local Notation half P := (P/2)%nat.
Definition deepFall P x : Prop := let '(_,(q,_,T,_)):=cascadeH P (half P-1) x in T+8*Z.of_N (LpN q)+6+scale (half P)<=0.
Theorem deep_marks P h x a b G i lo hi :
 (2<=h)%nat -> (h+S i<P)%nat -> fam good P h x -> highSlot P x a b G -> 512*scale P<15*chargeAt P x ->
 lo<=6*Z.of_N (LpN (P-S i))+2 -> lo<=KR P-3*x+6<=hi -> 6*Z.of_N (LpN P)+2+3*scale P<=hi ->
 let '(ws,(q,n,T,v)):=cascadeH P i x in
 fallsTo P (S i) x (sixLabel P::ws) q n T v /\ halted P h (lowStart P x+raise P (S i)) (P-S i) n T v /\ edge P n T /\ Forall (fun m=>lo<=m<=hi) (ws++[v]).
Proof.
 intros H2 J W Slot Hi0 Lo Lv Hi. pose proof (raise_nonneg i (P-1)) as Rn.
 assert (Top:15*(lowStart P x+raise P (S i))<8*scale P).
 { pose proof (raise_closed (S i) P ltac:(lia)) as A. pose proof (scale_pos (S P-S i)). rewrite scaleS in A. unfold lowStart. lia. }
 pose proof (cascadeH_runG good res_good P h x i a b G H2 W J Top Slot) as Run.
 destruct Slot as (G6 & Ha & Ng & E & U). pose proof Top as Top1. cbn [raise] in Top1.
 set (s:=lowStart P x+2*scale (S P)) in *.
 assert (Rs:reseed P h x s) by (apply reseed_add;[apply reseed_start|lia]).
 pose proof (W _ Rs) as Sd. pose proof (scale_pos P) as Xp.
 assert (Tr:track P s 0 P s) by (apply track_first;lia).
 pose proof (far_enough _ _ _ _ _ _ (proj1 Sd) (proj1 Tr) ltac:(lia) Ng) as N0'.
 pose proof (proj1 (proj1 Sd)) as Size.
 pose proof (reserve_big P (P-1) s ltac:(lia) N0') as Rv.
 assert (St:halted P h s (P-1) P s (KR P-3*x+6)).
 { unfold halted. replace (P-P)%nat with 0%nat by lia. rewrite Nat.add_0_r.
   split;[lia|]. split;[exact Tr|]. split;[exact N0'|]. split;[rewrite <-U;unfold label;lia|]. split;[exact Rv|]. apply child_shift;lia. }
 assert (Ed:edge P P s) by (split;[left;reflexivity|apply mod4_add;[exact (low_mod P x ltac:(lia))|apply scale_mod;lia]]).
 pose proof (later_marks good res_good P h lo hi H2 Hi i (P-1) _ P s (KR P-3*x+6) (fam_all good P h x _ W Rs) ltac:(lia) St ltac:(unfold s;lia) Ed
   ltac:(replace (P-1-i)%nat with (P-S i)%nat by lia;exact Lo) Lv) as M.
 unfold cascadeH in *. fold s in Run |- *. rewrite (seek_neg P s _ Ng) in *.
 destruct (later i (P-1+(P-P)) P s (KR P-3*x+6)) as [ws [[[q n] T] v]].
 destruct Run as (St2 & _ & F & _). destruct M as (M1 & M2 & M3).
 split;[exact F|]. split;[exact St2|]. split;[exact M3|]. apply Forall_app. split;[exact M1|constructor;[exact M2|constructor]].
Qed.
Theorem deep_numbers P h x a b G : RegSz P -> (P mod 4=0)%nat -> (2<=h)%nat -> (h+half P<P)%nat -> fam good P h x -> highSlot P x a b G -> 512*scale P<15*chargeAt P x -> 0<=x<=9*scale P -> deepFall P x ->
 let '(ws,(q,n,T,v)):=cascadeH P (half P-1) x in
 length (sixLabel P::ws)=half P /\ (half P+1<=n<=P)%nat /\ (q+n=P+half P)%nat /\ Forall (fun m=>scale (half P)+2<=m<=64*(scale P*scale P)) (ws++[v]) /\
 scale (half P)<= -T-8*Z.of_N (LpN q)-6<=64*(scale P*scale P) /\ (-T-8*Z.of_N (LpN q)-6) mod 4=2 /\ fellAll q T.
Proof.
 intros R M4 H2 J W Sl Hi X0 Deep.
 pose proof (KR_R P R) as KE. pose proof (AP_R P R) as AE. pose proof (L_A P R) as LA. pose proof (n_A P R) as NA. pose proof (A_big P R) as Bg. pose proof (proj1 R) as P0.
 change (4^Z.of_nat P) with (scale P) in *.
 pose proof (Nat.div_mod P 4 ltac:(lia)) as D4. pose proof (Nat.div_mod P 2 ltac:(lia)) as D2. pose proof (Nat.mod_upper_bound P 2 ltac:(lia)) as B2.
 assert (E2:P=(half P+half P)%nat) by (clear - D4 D2 B2 M4;lia).
 assert (SS:scale P=scale (half P)*scale (half P)) by (rewrite E2 at 1;apply scale_add).
 assert (XX:1000000*scale P<=scale P*scale P) by (apply Z.mul_le_mono_nonneg_r;lia).
 pose proof (scale_pos (half P)) as H0. pose proof (scale_mono (half P) P ltac:(lia)) as Hf.
 pose proof (LpN_Z (half P)) as Lh. fold (scale (S (half P))) in Lh. rewrite scaleS in Lh.
 pose proof (deep_marks P h x a b G (half P-1) (scale (half P)+2) (64*(scale P*scale P)) H2 ltac:(lia) W Sl Hi ltac:(replace (P-S (half P-1))%nat with (half P) by lia;lia) ltac:(lia) ltac:(lia)) as V.
 unfold deepFall in Deep. destruct (cascadeH P (half P-1) x) as [ws [[[q n] T] v]]. destruct V as (F & St & (Ed & T4) & All).
 destruct F as (Len & _ & _ & N & Q & _). replace (S (half P-1)) with (half P) in * by lia. assert (Qe:(q+n=P+half P)%nat) by lia.
 pose proof (LpN_Z q) as Lq. fold (scale (S q)) in Lq. rewrite scaleS in Lq. pose proof (scale_pos q) as Q0. pose proof (scale_pos n) as N0.
 assert (Nl:(half P+1<=n)%nat).
 { destruct Ed as [->|Ed];[lia|]. rewrite scaleS in Ed. destruct (le_lt_dec (half P+1) n) as [Y|Y];[exact Y|exfalso].
   assert (Mn:scale (S n)<=scale q) by (apply scale_mono;lia). rewrite scaleS in Mn. lia. }
 split;[exact Len|]. split;[lia|]. split;[exact Qe|]. split;[exact All|]. split;[split;[lia|]|split].
 - destruct Ed as [->|Ed].
   + destruct St as (_ & (_ & Tr) & _). replace (P-P)%nat with 0%nat in Tr by lia. change (scale 0) with 1 in Tr. pose proof (raise_nonneg (half P) P) as Rn. unfold lowStart,chargeAt in Tr. lia.
   + rewrite scaleS in Ed. pose proof (scale_mono n P ltac:(lia)). lia.
 - assert (Z4:exists c,T=4*c) by (exists (T/4);pose proof (Z.div_mod T 4 ltac:(lia));lia). destruct Z4 as (c & ->).
   replace (-(4*c)-8*Z.of_N (LpN q)-6) with (2+(-c-2*Z.of_N (LpN q)-2)*4) by ring. rewrite Z.mod_add by lia. reflexivity.
 - unfold fellAll. lia.
Qed.
(* where it fails *)
Theorem deep_window P h x a b G : RegSz P -> (P mod 4=0)%nat -> (2<=h)%nat -> (h+half P<P)%nat -> fam good P h x -> highSlot P x a b G -> 512*scale P<15*chargeAt P x -> 0<=x<=9*scale P -> ~deepFall P x ->
 exists t,(t<P)%nat /\ 8*scale (P-t)-160*scale (half P+t)<scale t*(15*chargeAt P x-512*scale P)<8*scale (P-t)+15*scale (half P)+50.
Proof.
 intros R M4 H2 J W Sl Hi X0 Not.
 pose proof (KR_R P R) as KE. pose proof (L_A P R) as LA. pose proof (n_A P R) as NA. pose proof (A_big P R) as Bg. pose proof (proj1 R) as P0. change (4^Z.of_nat P) with (scale P) in *.
 pose proof (Nat.div_mod P 2 ltac:(lia)) as D2. pose proof (Nat.mod_upper_bound P 2 ltac:(lia)) as B2.
 assert (XX:1000000*scale P<=scale P*scale P) by (apply Z.mul_le_mono_nonneg_r;lia).
 pose proof (scale_pos (half P)) as H0. pose proof (scale_mono (half P) P ltac:(lia)) as Hf.
 pose proof (LpN_Z (half P)) as Lh. fold (scale (S (half P))) in Lh. rewrite scaleS in Lh.
 pose proof (scale_mono (half P) (P-S (half P-1)) ltac:(lia)) as Hm. pose proof (LpN_Z (P-S (half P-1))) as Lm. fold (scale (S (P-S (half P-1)))) in Lm. rewrite scaleS in Lm.
 pose proof (deep_marks P h x a b G (half P-1) (scale (half P)+2) (64*(scale P*scale P)) H2 ltac:(lia) W Sl Hi ltac:(lia) ltac:(lia) ltac:(lia)) as V.
 unfold deepFall in Not. destruct (cascadeH P (half P-1) x) as [ws [[[q n] T] v]]. destruct V as (F & St & _).
 destruct F as (_ & _ & _ & N & Q & _). replace (S (half P-1)) with (half P) in * by lia. exists (P-n)%nat. split;[lia|].
 destruct St as (_ & (_ & E) & Ng & _). pose proof (raise_closed (half P) P ltac:(lia)) as A.
 replace (P-(P-n))%nat with n by lia. replace (half P+(P-n))%nat with (P-n+half P)%nat by lia.
 assert (S1:scale (S P-half P)=4*scale (half P)).
 { rewrite <-scaleS. f_equal. pose proof (Nat.div_mod P 4 ltac:(lia)). lia. }
 pose proof (LpN_Z q) as Lq. fold (scale (S q)) in Lq. assert (Up:scale (P-n)*scale (S P-half P)=scale (S q)) by (rewrite <-scale_add;f_equal;lia).
 rewrite scale_add. unfold marginSize in Ng. pose proof (scale_pos (P-n)) as Y0.
 set (y:=scale (P-n)) in *. set (Rr:=raise P (half P)) in *. set (u:=scale (S P-half P)) in *. set (c:=chargeAt P x) in *. set (X:=scale P) in *. set (hh:=scale (half P)) in *.
 rewrite scaleS in A. fold X in A. unfold lowStart in E. fold X c in E.
 assert (F1:15*T-8*scale n=y*(512*X-15*c)-40*(y*u)).
 { rewrite E. replace (15*(24*X-c+Rr)-8*X) with (512*X-15*c-40*u) by lia. ring. }
 assert (G0:y*u=4*(y*hh)) by (rewrite S1;ring). rewrite Up in F1,G0.
 replace (y*(512*X-15*c)) with (-(y*(15*c-512*X))) in F1 by ring. lia.
Qed.
