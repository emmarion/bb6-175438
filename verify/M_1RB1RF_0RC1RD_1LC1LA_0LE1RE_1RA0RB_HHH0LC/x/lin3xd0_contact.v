From BusyCoq Require BB62 Helper Individual62.
From L3 Require lin3b1_jump lin3d28_dd lin3e0_fastphi lin3e20_zone lin3e28_merge lin3e35_hcr lin3e35_kap lin3e38_k2 lin3e38_lvl lin3e38_sz lin3e38_win lin3e39_sz lin3e525_tick lin3e767_cross lin3e772_index lin3e772_res lin3e774_clock lin3e774_land lin3e774_residue lin3e774_third lin3e775_base lin3e775_child lin3e775_clock lin3e775_drop lin3e775_finish lin3e775_fit lin3e775_seed lin3e775_short lin3e775_walk lin3e9_inv lin3e9_unit lin3s7_blk lin3v04_res lin3v04_short lin3v08_short lin3x05_good.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3d28_dd lin3s7_blk lin3e9_unit lin3e9_inv lin3e20_zone lin3e28_merge.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e525_tick lin3e767_cross.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR lin3e570_row.rowIn.
From L3 Require Import lin3e775_child lin3e775_clock lin3e774_residue lin3e28_merge lin3e772_res lin3e774_clock lin3e774_land lin3e774_third lin3e775_short lin3e775_fit lin3e775_seed lin3e35_hcr lin3e772_index lin3e767_cross lin3e38_sz lin3e35_kap lin3e775_base lin3e775_drop lin3e775_finish lin3e775_walk.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Notation reserve := lin3e775_drop.reserve.
From L3 Require Import lin3e38_lvl lin3e38_win lin3e38_k2 lin3x05_good lin3e775_child.
Local Open Scope Z_scope.
Local Notation ChSz := lin3e39_sz.ChSz.
Theorem root_seed k x b :
 let P:=PL k 1 in let h:=(k+5)%nat in let T:=b*scale P-chargeAt P x in
 (3<=k)%nat -> x mod mZ h=c2K k ->
 digits P h T /\ (0<=T -> good P h T).
Proof.
 intros P h T K R.
 pose proof (P2_ka k K) as J. change (Pnx (PK k)) with P in J.
 assert (Size:(3*h+4<=P)%nat) by (unfold h;lia).
 set (M:=scale (S (S h))). set (a:=chargeAt P (c2K k)).
 destruct (scale_div (S (S h)) P ltac:(lia)) as [v V]. fold M in V.
 assert (D:digits P h T).
 { destruct (first_digit k x K R) as (d & z & E & L & U & H). fold P h M in E,L,U,H.
   split;[assumption|]. exists d,(z+(b-8)*v). split;[|exact (conj L (conj U H))].
   unfold T. unfold startT in E. rewrite V in E |- *. nia. }
 split;[exact D|]. intro X. split;[exact D|]. split;[exact X|].
 assert (W:mwin false P h h (Z.to_N (a mod M))=true) by exact (mwin2_K k K).
 assert (F:T= -a+(b*v-x/mZ h)*M).
 { pose proof (Z.div_mod x (mZ h) ltac:(pose proof (mZ_pos h);lia)) as U.
   rewrite R in U. unfold T,a,chargeAt. rewrite V.
   assert (M4:M=4*mZ h) by (unfold M;rewrite scaleS;reflexivity).
   rewrite M4. nia. }
 split.
 - exact (from_window P h a _ W X (ex_intro _ _ F)).
 - apply (from_window P h a _ W);[pose proof (scale_pos (S (S P)));lia|].
   exists (b*v-x/mZ h+16*v). rewrite F,(scaleS (S P)),(scaleS P),V. fold M. ring.
Qed.
Lemma root_low P x a b e :
 let G:=(sixGap P-e)%N in RegSz P -> (e<=4096)%N -> 360*scale P<15*chargeAt P x ->
 contactData P x G a b ->
 lowAim P a G=lowStart P x /\ label a b=KR P-3*x+6 /\ (a<=LpN (S P))%N.
Proof.
 intros G R E0 High C. destruct C as (Ha & Hg & B & U).
 pose proof (ample P R) as Am. pose proof (pow4_L P) as L. rewrite Nat2Z.inj_succ,Z.pow_succ_r in L by lia.
 pose proof (proj1 R) as Big. pose proof (LpN_lin P) as LB. unfold scale in High.
 assert (J:Z.of_N (bOf (S P) a)=KR P-4*x+4-Z.of_N e).
 { unfold G,sixGap in B. unfold sixGap in Am. rewrite lin3e0_fastphi.LpF_eq in B,Am. lia. }
 split.
 - unfold lowAim,lowStart,scale,chargeAt. rewrite (low_correction P ltac:(lia)),(proj1 (proj2 R)).
   rewrite (KR_R _ R) in B. lia.
 - split;[unfold label;lia|].
   destruct (N.le_gt_cases a (LpN (S P)));[lia|].
   pose proof (proj2 (bank_comparison P a x e R Ha J) ltac:(lia)) as F.
   unfold edgeAt in F. pose proof (N2Z.is_nonneg e). lia.
Qed.
Definition shortBand P x := 360*scale P<15*chargeAt P x /\ 15*chargeAt P x<=412*scale P.
Theorem root_short k x a b e :
 let P:=PL k 1 in let h:=(k+5)%nat in let G:=(sixGap P-e)%N in
 (3<=k)%nat -> x mod mZ h=c2K k -> (e<=4096)%N -> shortBand P x ->
 contactData P x G a b ->
 lowStart P x<0 /\ 0<=lowStart P x+scale (S P) /\ 6<=KR P-3*x+6 /\
 shorter P a b G P (lowStart P x) (KR P-3*x+6).
Proof.
 intros P h G K R E0 [High Band] C.
 pose proof (regPL k 1 K) as Rg. fold P in Rg.
 destruct (root_low P x a b e Rg E0 High C) as (E & U & Bd). fold G in E.
 set (T:=lowStart P x) in *. pose proof (scale_pos P) as Xp. pose proof (proj1 Rg) as Big.
 assert (Neg:T<0) by (unfold T,lowStart;lia).
 destruct (root_seed k x 24 K R) as [Dg _]. fold P h in Dg. change (24*scale P-chargeAt P x) with T in Dg.
 destruct C as (Ha & HG & B0 & U0).
 assert (Ck:clock P T 0 P (lowAim P a G)) by (rewrite E;apply first_clock;lia).
 destruct (reach_negative P h T P 0 P a b G) as (Stop & Drop);
   [exact Dg|exact Ck|lia|pose proof (proj1 Dg);unfold h;lia|lia|intro Z0;exfalso;exact (Z0 eq_refl)|exact Bd|exact HG|rewrite E;exact Neg|].
 rewrite E,U in Stop,Drop.
 set (v:=KR P-3*x+6) in *.
 destruct Stop as (L & _ & _ & Far & _ & V6 & Res & A).
 replace (P+(P-P))%nat with P in Res,A by lia.
 set (Y:=T+scale (S P)) in *.
 assert (EY:Y=28*scale P-chargeAt P x) by (unfold Y,T,lowStart;rewrite scaleS;lia).
 destruct (root_seed k x 28 K R) as [_ Gd]. fold P h in Gd. rewrite <-EY in Gd.
 assert (Y0:0<=Y) by lia.
 assert (Cl:complete h P P (Z.to_N Y)).
 { apply (narrow_first P h _ P (Gd Y0));[lia|lia|]. unfold Y. unfold marginSize in Far. lia. }
 split;[exact Neg|]. split;[exact Y0|]. split;[exact V6|].
 unfold shorter. cbv zeta. replace (P+(P-P))%nat with P by lia. fold Y.
 destruct (child_top P ltac:(lia)) as (Ok & Len & _ & Id & _).
 pose proof (first_digit k x K R) as (d & z & _ & _ & _ & M). fold P h in M.
 assert (Size:(4*N.of_nat (2*P+1)+7<=4^N.of_nat h)%N).
 { apply N2Z.inj_le. rewrite p4_NZ. unfold marginSize,scale in M. lia. }
 set (g0:=Z.to_N (reserve P T)) in *.
 assert (B:Z.of_nat 2+Z.of_N (cellsW (childWord P))+Z.of_N g0+Z.of_nat (hdd true)=
   -T-2*Z.of_nat P-6).
 { change (cellsW (childWord P)) with (kapG 3 P). unfold g0. rewrite Z2N.id by lia.
   unfold reserve. change (hdd true) with O. lia. }
 destruct (finish_child P h P P T true Y (childWord P) g0 2 v ltac:(unfold h in *;lia) Size
    ltac:(lia) ltac:(lia) Ok Len Id ltac:(unfold g0;lia) A Y0 Cl B)
    as (i & m & Cost & Path).
 exists i,m. split;[exact Cost|]. intros g l rr Hg.
 eapply evstep_progress_trans;[exact (Drop l (Dd *> [S0]^^(N.to_nat g) *> rr))|].
 unfold freshAt. replace (Z.to_nat (reserve P T)) with (N.to_nat g0) by (unfold g0;lia).
 exact (Path g l rr Hg).
Qed.
Theorem short_facts P x : RegSz P -> ChSz P -> (P mod 4=0)%nat -> let T:=lowStart P x in
 T<0 -> 0<=T+scale (S P) ->
 8*scale P<=shortToken P P T /\ shortToken P P T<=4096*(scale P*scale P) /\ shortToken P P T mod 4=2 /\
 0<=shortCost P P T /\ shortCost P P T mod 4=0 /\ shortCost P P T=shortE P P T+6*Z.of_nat P+12.
Proof.
 intros R Ch M4 T Neg Y0.
 pose proof (lin3v04_short.short_token_large P T R Neg) as Tk.
 pose proof (lin3v08_short.short_token_small P T R Y0) as TkU.
 assert (T4:T mod 4=0).
 { unfold T,lowStart,chargeAt. pose proof (scale_pos P).
   replace (24*scale P-(12*Z.of_nat P+16+4*x)) with ((6*scale P-3*Z.of_nat P-4-x)*4) by lia.
   apply Z.mod_mul. lia. }
 pose proof (proj1 R) as Big.
 pose proof (lin3v04_res.short_token_res P T ltac:(lia) T4) as TkR.
 destruct (lin3v08_short.short_even_pos P T R Neg) as (SE0 & SE4).
 pose proof (lin3v08_short.short_cost_form P T Ch) as SCF.
 assert (Md:exists z,Z.of_nat P=4*z).
 { apply Nat.mod_divide in M4;[|lia]. destruct M4 as [z E]. exists (Z.of_nat z). lia. }
 split;[exact Tk|]. split;[exact TkU|]. split;[exact TkR|]. split;[rewrite SCF;lia|]. split;[|exact SCF].
 destruct Md as [z Md]. rewrite SCF.
 pose proof (Z.div_mod (shortE P P T) 4 ltac:(lia)) as D4. rewrite SE4 in D4.
 replace (shortE P P T+6*Z.of_nat P+12) with ((shortE P P T/4+6*z+3)*4) by lia.
 apply Z.mod_mul. lia.
Qed.
