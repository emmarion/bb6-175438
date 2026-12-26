From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e134_tok lin3e137_cnt lin3e20_zone lin3e221_blocks lin3e221_loop lin3e223_cycle lin3e223_place lin3e223_token lin3e224_class lin3e227_relay lin3e35_kap lin3e368_origin lin3e395_band lin3e699_guard lin3e699_pin lin3e700_space lin3e705_end lin3e707_token lin3e712_rest lin3e714_train lin3e715_saved lin3e787_stop lin3e83_law lin3e91_chain lin3f01_enter lin3f01_guard lin3f01_site lin3f02_child lin3f27_link lin3h05_origin lin3h94_fold lin3h94_tail lin3h96_gap lin3h97_link lin3i03_fold lin3i03_front lin3i03_lead lin3i03_meter lin3i08_root lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e227_relay lin3e712_rest lin3e134_tok lin3e137_cnt lin3e223_token lin3e223_cycle lin3e223_place lin3e221_blocks lin3e368_origin lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e224_class lin3e91_chain lin3e787_stop lin3f01_enter lin3e699_guard lin3e699_pin lin3f01_site lin3f01_guard.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits measured.
From L3 Require Import lin3e705_end lin3f01_site lin3f01_guard lin3f02_child lin3e707_token lin3e714_train lin3e715_saved lin3e699_guard lin3e712_rest.
Local Open Scope nat_scope.
Local Opaque previousGaps.
From L3 Require Import lin3e20_zone lin3e223_place lin3e705_end lin3f01_site lin3f01_guard lin3e787_stop lin3e700_space lin3e712_rest lin3e714_train lin3e715_saved lin3f02_child lin3i03_meter lin3i03_front lin3i08_root lin3i03_fold lin3i03_lead lin3h05_origin lin3h94_tail lin3h94_fold.
Local Open Scope nat_scope.
Lemma three_left n : level n mod 4=3 -> Nat.even (S n)=true /\ leftCount (S n)=1.
Proof.
 intro K. unfold level in K. replace (S (S n)+2) with (n+4) in K by lia.
 pose proof (Nat.div_mod_eq (n+4) 4) as D. pose proof (Nat.div_mod_eq (S n) 4) as E.
 pose proof (Nat.mod_upper_bound (S n) 4 ltac:(lia)) as B.
 assert (M:S n mod 4=0) by lia.
 split.
 - assert (X:S n=2*(2*(S n/4))) by lia. rewrite X. rewrite Nat.even_mul. reflexivity.
 - apply lin3f02_child.left_one. left. exact M.
Qed.
Lemma three_full n q :
 let k:=level n in let j:=nextEight (20+8*q+8) in let d:=twoExtra (S (S (3+2*q))) in
 partialSpace n q -> tailArith k q CrossTwo ->
 (4*2^pK k<=3840*Yq k j (2+S d))%Z.
Proof.
 intros k j d Room Ar.
 destruct (turn_facts n q Room) as (K & J & E & _). fold k in K,J,E.
 assert (Ej:j=20+8*(q+2)) by (unfold j,nextEight;lia).
 assert (Ed:d=3+2*(q+2)) by (unfold d,twoExtra;lia).
 rewrite Ej,Ed. rewrite J in E. unfold largeExp in E.
 pose proof (lin3e134_tok.Yq_j1 k K (20+8*(q+2)) (2+(3+2*(q+2))) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B0.
 change (S (2+(3+2*(q+2)))) with (2+S (3+2*(q+2))) in B0.
 assert (U:Yq k (20+8*(q+2)) (2+(3+2*(q+2)))=lin3e699_pin.measured k q) by exact (lin3e699_guard.meter_formula k (q+2)).
 rewrite U in B0. cbv beta iota zeta delta [tailArith] in Ar.
 assert (Pos:(0<2^pK k)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 set (a:=(2^pK k)%Z) in *. clearbody a.
 set (y:=lin3e699_pin.measured k q) in *. clearbody y.
 set (Y1:=Yq k (20+8*(q+2)) (2+S (3+2*(q+2)))) in *. clearbody Y1.
 clear - B0 Ar Pos. lia.
Qed.
Theorem three_site_pass n q rear src :
 let m:=S n in let k:=level n in let d:=twoExtra (S (S (3+2*q))) in
 let j:=nextEight (20+8*q+8) in
 let u:=turnsLeft m (S (18+4*q)) in let b:=Nat.even u in
 k mod 4=3 ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 tailArith k q CrossTwo ->
 gates k (20+8*q+8) (S (S (3+2*q))) ->
 enables k j d -> ~enables k (j+2) (S d) ->
 4<=u ->
 tailSite n q rear CrossTwo src ->
 exists dst qq,src -[tm]->+ dst /\
  qq+(if b then 1 else 0)=2*PK k+7+u*(PK k+3)+S d /\
  passedM (lin3e395_band.initial_width m (Fb1R m)) m b qq 3 (trailRuns (previousGaps k q) rear) dst.
Proof.
 intros m k d j u b K4 Room Room2 Ar Gt En Bad U4 (h & a & t' & g & R & TD & _ & At).
 destruct (three_left n K4) as (Ev & One). fold m in Ev,One.
 pose proof (three_full n q Room Ar) as Full. fold k j d in Full.
 assert (K:3<=k) by (unfold k,level;lia).
 pose proof TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & HR).
 destruct (lin3h96_gap.crossing_gap k _ _ s mm K Gt En CD) as (Wb & Wr).
 assert (Ej:firstIndex false (18+4*q)=j) by (unfold j,firstIndex,origin,nextEight;lia).
 assert (Ed:3+2*(q+2)=d) by (unfold d,twoExtra;lia).
 rewrite Ej,Ed in HR. rewrite Ed in Ht.
 set (w:=lowerGap k j d (bigToken s mm)) in *.
 set (Rr:=trailRuns (previousGaps k q) rear) in *.
 assert (FD:first_dateO false k<=q) by exact (proj1 Room).
 assert (Cn:2*pairsO false (S q)<=cntA m false) by (unfold pairsO;cbn [origin];lia).
 pose proof (slot_line false k q FD) as I. cbv zeta in I.
 change (pairsO false q) with (18+4*q) in I.
 assert (N0:2*S (18+4*q)+4<=cntA m false) by lia.
 subst h t' g R.
 change (trailIndex k (S (18+4*q))) with (trailIndexO k false (S (18+4*q))) in Ea. subst a.
 destruct (met_final_foldO false n (Fb1R m) (S (18+4*q)) _ _ _ _ src Ev One I N0 At) as (c2 & R2 & F).
 destruct (met_pass_frontO false n (Fb1R m) (S (18+4*q)) _ _ _ _ c2 Ev One F) as (mid & R3 & Fr).
 destruct (lin3i03_front.met_pass_trail (lin3e395_band.initial_width m (Fb1R m)) false n (Fb1R m) q w Rr mid
   Ev One FD Cn En Bad Full U4 Wb Fr) as (dst & qq & R4 & Sz & Pd).
 assert (W3:lin3e105_skel.rN (N.of_nat w)=3) by exact Wr. rewrite W3 in Pd.
 exists dst,qq.
 split;[exact (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ R2 R3) R4)|].
 split;[exact Sz|exact Pd].
Qed.
Theorem three_site_reading n q rear src :
 let m:=S n in let k:=level n in let d:=twoExtra (S (S (3+2*q))) in
 let j:=nextEight (20+8*q+8) in
 let u:=turnsLeft m (S (18+4*q)) in let gs:=previousGaps k q in
 k mod 4=3 ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 tailArith k q CrossTwo ->
 gates k (20+8*q+8) (S (S (3+2*q))) ->
 enables k j d -> ~enables k (j+2) (S d) ->
 4<=u ->
 Forall (taggedGap (upperP k)) gs ->
 2*PK k+8+u*(PK k+3)+S d+length gs<=limit (upperP k) ->
 (Nat.even u=false -> gs<>[]) ->
 tailSite n q rear CrossTwo src ->
 exists dst qq,src -[tm]->+ dst /\
  qq+1=2*PK k+7+u*(PK k+3)+S d+length gs /\
  metAt (lin3e395_band.initial_width m (Fb1R m)) m (lin3h97_link.frontS 9 (upperP k) lin3f27_link.FE qq) (den rear) dst.
Proof.
 intros m k d j u gs K4 Room Room2 Ar Gt En Bad U4 Tg Lim Ne Site.
 destruct (three_site_pass n q rear src K4 Room Room2 Ar Gt En Bad U4 Site) as (dst & qq & Run & Sz & Pa).
 fold m k d j u gs in Sz,Pa.
 assert (K:3<=k) by (unfold k,level;lia).
 pose proof (proj1 (lin3e707_token.large_scale k K)) as Big.
 assert (P0:128<=upperP (S m+2)).
 { change (S m+2) with k. unfold upperP,Pnx,PK. lia. }
 assert (Q64:64<=qq).
 { destruct (Nat.even u);unfold PK in Sz;lia. }
 change (upperP k) with (upperP (S m+2)) in Tg,Lim.
 destruct (Nat.even u) eqn:Eu.
 - destruct (met_gaps _ m qq gs rear dst P0 Tg Q64 ltac:(lia) Pa) as (d2 & R2 & Pa2).
   exists d2,(qq+length gs). split;[exact (progress_evstep_trans _ _ _ _ Run R2)|].
   split;[lia|]. exact Pa2.
 - destruct gs as [|g gs'] eqn:Eg;[exfalso;exact (Ne eq_refl eq_refl)|].
   inversion Tg as [|x xs Tg1 Tg2]. subst x xs. cbn [length] in *.
   destruct (met_turn _ m qq g gs' rear dst P0 Tg1 Q64 ltac:(lia) Pa) as (d1 & R1 & Pa1).
   destruct (met_gaps _ m qq gs' rear d1 P0 Tg2 Q64 ltac:(lia) Pa1) as (d2 & R2 & Pa2).
   exists d2,(qq+length gs'). split;[exact (progress_evstep_trans _ _ _ _ Run (evstep_trans _ _ _ _ R1 R2))|].
   split;[lia|]. exact Pa2.
Qed.
