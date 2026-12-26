(* lin3xu9_visit: THE CASCADE VISIT WITH ITS SIZES, over any residue: lin3xu9_cast.visitBG / visitHG plus the ranges of the markers, of the value and of the number of markers left.
   endSizes P lo hi ws n T v : what lin3xu9_price.drop_walk and marker_trail ask.  Register only: no level, no route, no old base. *)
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
Definition endSizes P lo hi ws n T v := (P<=2*n+3)%nat /\ -T<=8*scale P /\ T mod 4=0 /\ Forall (fun m=>lo<=m<=hi) (ws++[v]).
Lemma low_mod P x : (1<=P)%nat -> lowStart P x mod 4=0.
Proof.
 intro H. unfold lowStart,chargeAt. replace (24*scale P-(12*Z.of_nat P+16+4*x)) with ((6*scale P-3*Z.of_nat P-4-x)*4) by lia. apply Z.mod_mul. lia.
Qed.
Lemma later_head j q n T v : let '(ws,(_,_,_,w)):=later j q n T v in List.hd w ws=v.
Proof.
 destruct j as [|j];cbn [later];[reflexivity|].
 destruct (seek n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2)) as [[u Y] w0]. destruct (later j (q-1+(n-u)) u Y w0) as [ws [[[q1 u1] Y1] w1]]. reflexivity.
Qed.
Section Sizes.
Variable Rq : nat->nat->Z->Prop.
Hypothesis HR : Residue Rq.
Theorem slot_visit P h x a b e j lo hi :
 RegSz P -> (2<=h)%nat -> (h+j<P)%nat -> fam Rq P h x -> lin3xt9_core.ddSlot P x e a b -> onStrip P j x ->
 lo<=6*Z.of_N (LpN (P-j))+2 -> lo<=KR P-3*x+6 -> KR P-3*x+6+3*scale P<=hi -> 6*Z.of_N (LpN P)+2+3*scale P<=hi ->
 let '(ws,(q,n,T,v)):=cascade P j x in
 fallsTo P j x ws q n T v /\ childOf (pos P a b (sixGap P-e) P) ws q n T v /\ endSizes P lo hi ws n T v /\ KR P-3*x+6<=List.hd v ws.
Proof.
 intros Rg H2 J W Slot Str Lo Lv Hv Hi. pose proof Str as [Top Slope]. pose proof Slot as [E0 C]. pose proof (raise_nonneg j P) as Rn.
 pose proof (visitBG Rq HR P h x a b e j Rg H2 J W Slot Str) as Vis.
 assert (High:352*scale P<15*chargeAt P x) by (unfold lowStart in Top;lia).
 destruct (lin3exk_contact.low_root P x a b e Rg E0 High C) as (E & U & B & I).
 pose proof (cascade_runG Rq HR P h x j a b (sixGap P-e) H2 W J Top E U B I (proj1 (proj2 C))) as Run.
 pose proof (W _ (reseed_start P h x)) as Sd. pose proof (scale_pos P) as Xp.
 assert (Tr:track P (lowStart P x) 0 P (lowAim P a (sixGap P-e))) by (rewrite E;apply track_first;lia).
 assert (Cap:lowAim P a (sixGap P-e)<scale (S (S P))) by (rewrite E,!scaleS;lia).
 pose proof (seek_lowG Rq HR P h _ P Sd ltac:(lia) P O P a b (sixGap P-e) Tr ltac:(lia) ltac:(lia) Cap B (proj1 (proj2 C)) ltac:(rewrite E;exact I)) as F.
 cbv zeta in F. rewrite E,U in F.
 pose proof (seek_edge P (lowStart P x) (KR P-3*x+6) (low_mod P x ltac:(lia))) as Se.
 pose proof (seek_sizeU P (lowStart P x) (KR P-3*x+6) ltac:(lia) (low_mod P x ltac:(lia))) as Sz.
 unfold cascade,priceSeek in *. destruct (seek P (lowStart P x) (KR P-3*x+6)) as [[n0 T0] v0].
 destruct F as [St _]. destruct Se as [Se Sm]. destruct Sz as [_ Sz].
 assert (N0:(h<n0<=P)%nat) by (unfold halted in St;tauto).
 assert (Ed:edge P n0 T0) by (split;[destruct Se as [(A & _)|A];[left;exact A|right;exact A]|apply Sm;lia]).
 pose proof (later_marks Rq HR P h lo hi H2 Hi j P _ n0 T0 v0 (fam_all Rq P h x _ W (reseed_start P h x)) ltac:(lia) St Top Ed Lo ltac:(lia)) as M.
 pose proof (later_head j (P+(P-n0)) n0 T0 v0) as Hh.
 destruct (later j (P+(P-n0)) n0 T0 v0) as [ws [[[q n] T] v]].
 destruct Vis as [V1 V2]. destruct Run as (St2 & _). destruct M as (M1 & M2 & M3).
 rewrite (raise_last j P),Z.add_assoc in Slope by lia.
 destruct (last_small P h _ (P-j) n T v ltac:(lia) St2 M3 Slope) as [T8 Nl].
 split;[exact V1|]. split;[exact V2|]. split;[|rewrite Hh;lia].
 split;[exact Nl|]. split;[exact T8|]. split;[exact (proj2 M3)|]. apply Forall_app. split;[exact M1|constructor;[exact M2|constructor]].
Qed.
Theorem high_visit P h x a b G i lo hi :
 (2<=h)%nat -> (h+S i<P)%nat -> fam Rq P h x -> highSlot P x a b G -> onStrip P (S i) x ->
 lo<=6*Z.of_N (LpN (P-S i))+2 -> lo<=KR P-3*x+6<=hi -> 6*Z.of_N (LpN P)+2+3*scale P<=hi ->
 let '(ws,(q,n,T,v)):=cascadeH P i x in
 fallsTo P (S i) x (sixLabel P::ws) q n T v /\ childOf (pos (P-1) a b G P) ws q n T v /\ endSizes P lo hi ws n T v.
Proof.
 intros H2 J W Slot Str Lo Lv Hi. pose proof Str as [Top Slope]. pose proof (raise_nonneg i (P-1)) as Rn.
 pose proof (visitHG Rq HR P h x a b G i H2 J W Slot Str) as Vis.
 pose proof (cascadeH_runG Rq HR P h x i a b G H2 W J Top Slot) as Run.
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
 pose proof (later_marks Rq HR P h lo hi H2 Hi i (P-1) _ P s (KR P-3*x+6) (fam_all Rq P h x _ W Rs) ltac:(lia) St ltac:(unfold s;lia) Ed
   ltac:(replace (P-1-i)%nat with (P-S i)%nat by lia;exact Lo) Lv) as M.
 unfold cascadeH in *. fold s in Vis,Run |- *. rewrite (seek_neg P s _ Ng) in *.
 destruct (later i (P-1+(P-P)) P s (KR P-3*x+6)) as [ws [[[q n] T] v]].
 destruct Vis as [V1 V2]. destruct Run as (St2 & _). destruct M as (M1 & M2 & M3).
 rewrite (raise_last (S i) P),Z.add_assoc in Slope by lia.
 destruct (last_small P h _ (P-S i) n T v ltac:(lia) St2 M3 Slope) as [T8 Nl].
 split;[exact V1|]. split;[exact V2|].
 split;[exact Nl|]. split;[exact T8|]. split;[exact (proj2 M3)|]. apply Forall_app. split;[exact M1|constructor;[exact M2|constructor]].
Qed.
End Sizes.
