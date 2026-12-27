(* 11 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 e105_to_e107_skel e105_to_e707_train e111_to_e612_bound e115_to_e362_gate e12_to_e17_bval e131_to_f44_vnil
 e17_to_f74_low e184_to_e227_upper e200_to_i39_walk e202_to_i05_turn e20_to_ex5_tie e213_to_e220_choice e227_to_e335_child e259_to_i38_budget
 e308_factor_to_test e331_pack_to_pack e33_to_e115_p10 e395_to_e761_measure e448_to_f23_slots e450_to_xi2_site e457_to_i08_pass e477_to_f03_head
 e499_to_e512_hit e51_to_e93_frz e687_to_x04_spent e708_to_x04_series e714_to_x04_gap e734_to_x03_tape e741_to_v11_wordall e74_to_e196_spill
 e758_to_i03_fold e775_to_xu2_fall e82_to_e456_cap e83_to_e89_tokj e84_to_e714_step e84_to_zq_form e89_to_e701_range e92_to_e509_factor f02_to_zq_fold
 f11_to_f80_f12_child f14_to_v04_gain f14_to_v07_marg f14_to_v16_word f15_to_w59_price f17_to_h93_rows h94_to_x28_fser v04_band_to_bsite.
From L3 Require lin3v20_trail4.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3i05_law.
Import lin3e221_loop lin3e137_cnt lin3e705_end lin3f02_child.
Lemma two_left n : level n mod 4=2 -> Nat.even (S n)=false /\ leftCount (S n)=2.
Proof.
 intro H0. assert (H:(n+4) mod 4=2) by (replace (n+4) with (level n) by (unfold level;lia);exact H0).
 pose proof (Nat.div_mod_eq (n+4) 4) as D. rewrite H in D.
 set (d:=(n+4)/4) in *.
 assert (M:S n mod 4=3).
 { symmetry. apply (Nat.mod_unique _ 4 (d-1) 3);lia. }
 assert (Z:Nat.odd (S n)=true) by (apply Nat.odd_spec;exists (2*(d-1)+1);lia).
 split;[unfold Nat.odd in Z;destruct (Nat.even (S n));[discriminate|reflexivity]|].
 pose proof (left_one (S n)) as L. unfold leftCount in *.
 destruct (Nat.even (cntA (S n) false));[reflexivity|].
 destruct (proj1 L eq_refl) as [A|A];rewrite M in A;discriminate.
Qed.
End lin3i05_law.

Module lin3i08_root.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e227_relay lin3e137_cnt lin3e223_cycle lin3e221_blocks lin3e35_kap lin3e91_chain lin3e707_token
 lin3e707_train lin3f10_guard lin3e707_cost lin3e331_unit lin3e93_sweep lin3f16_older lin3e20_zone lin3e223_place lin3h96_walk lin3e456_mar
 lin3e705_end lin3f01_site lin3f01_guard lin3e787_stop lin3e700_space lin3e712_rest lin3e714_train lin3e715_saved lin3i05_turn lin3i05_law
 lin3i03_meter lin3i03_front lin3i08_pass.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured previousGaps.
Theorem met_site_pass n q rear src :
 let m:=S n in let k:=level n in let t:=S (3+2*(q+2)) in
 let u:=turnsLeft m (S (18+4*q)) in let b:=negb (Nat.even u) in
 k mod 4=2 ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 chooseStop k q=CrossTwo -> tailArith k q CrossTwo ->
 gates k (20+8*q+8) (S (S (3+2*q))) ->
 enables k (nextEight (20+8*q+8)) (twoExtra (S (S (3+2*q)))) ->
 4<=u ->
 tailSite n q rear CrossTwo src ->
 exists dst qq,src -[tm]->+ dst /\
  qq+(if b then 1 else 0)=sweep_size m+2*PK k+6+u*(PK k+3)+t /\
  64<=qq<=lin3e707_train.ceiling k /\
  passedM (startMeter m (Fb1R m)) m b qq 3 (trailRuns (previousGaps k q) rear) dst.
Proof.
 intros m k t u b K4 Room Room2 Stop Ar Gt En U4 (h & a & t' & g & R & TD & _ & At).
 destruct (two_left n K4) as (Ev & Two). fold m in Ev,Two.
 pose proof TD as (_ & s & mm & _ & TDm). cbv zeta in TDm. destruct TDm as (Hh & Ht & _).
 subst h t'.
 exact (met_pair_pass n q rear (Fb1R m) _ a _ g R src Ev Two Room Room2 Stop Ar Gt En U4 TD At).
Qed.
Lemma trail_cons g gs (R:list run) : trailRuns (g::gs) R=trailRuns [g] (trailRuns gs R).
Proof. exact (lin3e323_base.split_trail [g] gs R). Qed.
Theorem met_turn M m q g gs (R:list run) (src:Q*tape) :
 let P:=upperP (S m+2) in
 128<=P -> taggedGap P g -> 64<=q -> q<=limit P ->
 passedM M m false q 3 (trailRuns (g::gs) R) src ->
 exists dst,src -[tm]->* dst /\ passedM M m true q 3 (trailRuns gs R) dst.
Proof.
 intros P P0 ((Lo & Hi) & R3) Q Lim Pa. unfold passedM in *. fold P in Pa|-*.
 refine (met_step M m _ _ _ _ src _ Pa).
 intros e Me. unfold deadR in Me.
 assert (R9:rOK 9) by (unfold rOK;lia).
 pose proof (big_price P P0) as Y64.
 pose proof (small_cost P q P0 ltac:(unfold limit in Lim;lia)) as Sc.
 destruct (turn_v 9 (p4 P) 1 q e g R9 Y64 Q Me ltac:(lia) Hi) as (d & V & Md).
 rewrite R3 in Md.
 assert (V1:vtrain e [g]=Some d) by (cbn [vtrain];rewrite V;reflexivity).
 do 2 eexists. exists d. split;[exact (trainM_ok _ _ _ V1)|]. split;[exact Md|].
 rewrite trail_cons,trailRuns_den,markers. reflexivity.
Qed.
Theorem met_gaps M m q gs (R:list run) (src:Q*tape) :
 let P:=upperP (S m+2) in
 128<=P -> Forall (taggedGap P) gs -> 64<=q -> q+length gs<=limit P ->
 passedM M m true q 3 (trailRuns gs R) src ->
 exists dst,src -[tm]->* dst /\ passedM M m true (q+length gs) 3 R dst.
Proof.
 intros P P0 F Q Lim Pa. unfold passedM in *. fold P in Pa|-*.
 refine (met_step M m _ _ _ _ src _ Pa).
 intros e Me. unfold deadR in Me.
 destruct (tagged_train 9 P KE 1 gs ltac:(lia) P0 ltac:(discriminate) F q e Q Lim Me) as (d & V & Md).
 do 2 eexists. exists d. split;[exact (trainM_ok _ _ _ V)|]. split;[exact Md|].
 rewrite trailRuns_den,markers. reflexivity.
Qed.
Theorem met_site_reading n q rear src :
 let m:=S n in let k:=level n in let t:=S (3+2*(q+2)) in
 let u:=turnsLeft m (S (18+4*q)) in let gs:=previousGaps k q in
 k mod 4=2 ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 chooseStop k q=CrossTwo -> tailArith k q CrossTwo ->
 gates k (20+8*q+8) (S (S (3+2*q))) ->
 enables k (nextEight (20+8*q+8)) (twoExtra (S (S (3+2*q)))) ->
 4<=u ->
 Forall (taggedGap (upperP k)) gs -> length gs<=lin3e707_train.ceiling k ->
 (Nat.even u=true -> gs<>[]) ->
 tailSite n q rear CrossTwo src ->
 exists dst qq,src -[tm]->+ dst /\
  qq+1=sweep_size m+2*PK k+6+u*(PK k+3)+t+length gs /\
  metAt (startMeter m (Fb1R m)) m (lin3h97_link.frontS 9 (upperP k) lin3f27_link.FE qq) (den rear) dst.
Proof.
 intros m k t u gs K4 Room Room2 Stop Ar Gt En U4 Tg Len Ne Site.
 destruct (met_site_pass n q rear src K4 Room Room2 Stop Ar Gt En U4 Site) as (dst & qq & Run & Sz & (Q64 & Qc) & Pa).
 fold m k t u gs in Sz,Pa,Qc.
 assert (K:3<=k) by (unfold k,level;lia).
 pose proof (proj1 (lin3e707_token.large_scale k K)) as Big.
 assert (P0:128<=upperP (S m+2)).
 { change (S m+2) with k. unfold upperP,Pnx,PK. lia. }
 assert (Lim:2*lin3e707_train.ceiling k<=limit (upperP (S m+2))).
 { change (S m+2) with k. unfold lin3e707_train.ceiling,limit,upperP,Pnx,PK.
   pose proof (Nat.pow_le_mono_l (2*(4*P0K k+16)) (4*(4*(2*P0K k+2)+8)+16) 2 ltac:(lia)) as H.
   rewrite !Nat.pow_2_r in *. lia. }
 change (upperP k) with (upperP (S m+2)) in Tg.
 destruct (Nat.even u) eqn:Eu;cbn [negb] in Sz,Pa.
 - destruct gs as [|g gs'] eqn:Eg;[exfalso;exact (Ne eq_refl eq_refl)|].
   inversion Tg as [|x xs Tg1 Tg2]. subst x xs. cbn [length] in *.
   destruct (met_turn _ m qq g gs' rear dst P0 Tg1 Q64 ltac:(lia) Pa) as (d1 & R1 & Pa1).
   destruct (met_gaps _ m qq gs' rear d1 P0 Tg2 Q64 ltac:(clear - Len Lim Qc k m;lia) Pa1) as (d2 & R2 & Pa2).
   exists d2,(qq+length gs'). split;[exact (progress_evstep_trans _ _ _ _ Run (evstep_trans _ _ _ _ R1 R2))|].
   split;[lia|]. exact Pa2.
 - destruct (met_gaps _ m qq gs rear dst P0 Tg Q64 ltac:(lia) Pa) as (d2 & R2 & Pa2).
   exists d2,(qq+length gs). split;[exact (progress_evstep_trans _ _ _ _ Run R2)|].
   split;[lia|]. exact Pa2.
Qed.
End lin3i08_root.

Module lin3i16_three.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e227_relay lin3e134_tok lin3e137_cnt lin3e223_token lin3e223_cycle lin3e221_blocks lin3e368_origin
 lin3e83_law lin3e35_kap lin3e224_class lin3e91_chain lin3f01_enter lin3e699_pin lin3e707_token lin3e699_guard lin3e20_zone lin3e223_place
 lin3e705_end lin3f01_site lin3f01_guard lin3e787_stop lin3e700_space lin3e712_rest lin3e714_train lin3e715_saved lin3f02_child lin3i03_meter
 lin3i03_front lin3i08_root lin3i03_fold lin3i03_lead lin3h05_origin lin3h94_tail lin3h94_fold.
Local Opaque trailIndex lin3f01_trail.headFits measured previousGaps.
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
End lin3i16_three.

Module lin3zg_pinch.
(* the sweep and the first units behind a met pinch, for any tail series; the four stops (switch, merge, one, three) are instances *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e37_lean lin3e137_cnt lin3e36_res lin3e35_kap lin3e96_ind lin3e478_moves lin3e331_unit lin3e707_train
 lin3e216_room lin3e93_sweep lin3e709_walk lin3e707_token lin3e223_place lin3e20_zone lin3h96_series lin3e196_train lin3e455_op lin3e456_mar
 lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3e787_stop lin3e700_space lin3f10_guard lin3i05_pinch lin3i05_unit lin3i05_res
 lin3e758_meter lin3i03_meter lin3i39_walk lin3e705_gate lin3f14_child lin3e108_l1s lin3e368_origin lin3f11_walk.
Local Opaque lin3f01_enter.trailIndex headFits lin3e699_pin.measured.
Theorem met_pinch n h a t Fb g R src :
 let m:=S n in let k:=level n in let u:=turnsLeft m h in
 let b:=negb (Nat.even u) in
 Nat.even m=false -> leftCount m=2 ->
 seriesW k g t (tailSeed m+1) u (trlO k (i0K k+(a-2)) t g [] (plan k (tailOffset m) (u-1))) /\
 1<=u /\ 2*t+2*u<=cntA m false+2 /\ 4<=a /\ firstIndex false h=i0K k+a /\ 2*h+4<=cntA m false -> 4<=u ->
 (L6K k<=g)%N -> (Z.of_N g<=64*p4 (upperP k))%Z ->
 tailAt n (Lres m Fb) h a t g R src ->
 exists dst qe c,src -[tm]->+ dst /\
  qe=sweep_size m+PK k+3+u*(PK k+3)+t /\
  (64<=qe /\ qe+4*PK k+16<=lin3e707_train.ceiling k) /\
  (b=false -> c=lin3e105_skel.rN g) /\
  (c=lin3e105_skel.rN g \/ c=4+lin3e105_skel.rN g mod 2) /\
  lin3i44_pass.enteredM (lin3i08_pass.startMeter m Fb) m b qe c R dst.
Proof.
 intros m k u b Ev Two (Ser & U1 & Sm & A4 & Xa & N) U4 Pay Cap Start.
 pose proof (residue_one m Fb) as Res.
 assert (K:3<=k) by (unfold k,level;lia).
 assert (O:Nat.odd m=true) by (unfold Nat.odd;rewrite Ev;reflexivity).
 unfold tailSeed in Ser. rewrite Ev,Two in Ser. change (2*2-1+1) with 4 in Ser.
 destruct (pair_pinch n Fb h a t g R src Ev Two A4 Xa N Start)
   as (mid & gz & P0 & Gz & W0 & G0 & n0 & Rp0 & Span & Run0).
 fold m k in Gz,Run0.
 destruct (pair_index n h a A4 Xa N Two) as (_ & _ & Li). fold m k in Li.
 rewrite Li in Gz.
 pose proof (gap_broad m gz Ev) as Gb. cbv zeta in Gb.
 replace (m+3) with k in Gb by (unfold m,k,level;lia). specialize (Gb Gz).
 destruct (pair_cap m Ev Two) as (X5 & T5). change (S m+2) with k in X5,T5.
 set (i:=i0K k+(nnL m-3)) in *.
 assert (R5:rOK 5) by (unfold rOK;lia).
 assert (R8:rOK 8) by (unfold rOK;(clear; lia)).
 assert (R9:rOK (8+1)) by (unfold rOK;(clear; lia)).
 pose proof (snugR_mono 5 8 k KV 1 _ 1 _ ltac:((clear; lia)) (swept_start m Fb O Res)) as D0.
 pose proof (pinch_size m) as Sz. change (S m+2) with k in Sz.
 set (q0:=sweep_size m) in *.
 destruct (large_scale k K) as (Big & B1 & B2).
 pose proof (count_smallO false n) as Cs. fold m k in Cs.
 assert (Ub:u<=P0K k) by (clear - Big Cs Sm k m u;lia). assert (Tb:t<=P0K k) by lia.
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)).
 { unfold PK. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). (clear - H k u; lia). }
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. clear - k;lia. }
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;lia).
 assert (Mv:P0K k*(2*P0K k+5)=2*(P0K k*P0K k)+5*P0K k) by (clear - k; lia).
 destruct (first_unit 8 k q0 (sweptC m Fb) (N.of_nat gz) R8 K ltac:(lia) ltac:(lia) D0 Gb) as (d1 & E1 & F1).
 destruct (marks_read 8 k i (q0+PK k+2) _ d1 R8 K X5 T5 ltac:(clear - Big PKe Sz k q0;lia) ltac:(clear - Big Cl PKe Sz k q0;lia) F1) as (d2 & V2 & F2).
 destruct (lin3i03_walk.series_walkR 8 k g t 4 u _ R8 K Ser true (q0+PK k+2+5) d2 ltac:(clear - Big PKe Sz k q0;lia) ltac:(clear - Big Cl Mu PKe Sz Tb k q0 u;lia) F2)
   as (d3 & w1 & xs & obj & len & Step & Lv & Wl & Bx & _ & I & Eq).
 change (lastSide true u) with b in Lv,I.
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Up:(p4 (PK k)<=p4 (upperP k))%Z).
 { apply compare_p4. unfold upperP,Pnx. clear - Big PKe k;lia. }
 pose proof (proj1 (proj1 (last_gap k K))) as Glo.
 destruct (gap_entryR 8 k b w1 xs g (p4 (upperP k)) d3 R8 R9 K ltac:(clear - Big PKe Sz U4 Wl k m q0 u;lia) ltac:(destruct b;(clear - Big Cl I Mu PKe Sz Tb k q0 u;lia)) Bx Up
   (lift_ok 8 (upperP k) w1 R8 ltac:(unfold upperP,Pnx;(clear - Big Mu4 PKe Sz U4 Wl h k m q0 u; lia)))
   ltac:(clear - Cap Glo Pay k;lia) Lv) as (e & V4 & Me).
 pose proof (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ E1:StepM _ (lin3e51_sweepv.objsV [lastA k gz]) _ _)
   (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V2)
   (StepM_trans _ _ _ _ _ _ _ Step (trainM_ok _ _ _ V4)))) as [Run Cost].
 destruct (Run _ _ Rp0 (Lpin m) n0 (den R 0inf)) as (W' & G' & t' & Rp' & X & EqM).
 cbv beta in X.
 rewrite <-!markers,<-(Eq R) in X.
 rewrite <-(read_full k i 4 (L6K k) _ K X5),<-as_A in X.
 assert (J:plan k (tailOffset m) (turnsLeft m h-1)<>[]).
 { intro C. apply (f_equal (@length _)) in C. rewrite plan_length in C. discriminate. }
 rewrite (reset_G k _ _ J) in Run0.
 exists (cfgS e W' (Lpin m) t' ([S0]^^(N.to_nat G') *> den R 0inf)),(w1+length xs+(if b then 0 else 1)),(resE b xs g).
 split;[exact (progress_trans _ _ _ _ P0 (progress_evstep_trans _ _ _ _ Run0 X))|].
 split;[destruct b;(clear - I k q0 u;lia)|]. split;[destruct b;(clear - Big Cl I Mu PKe Sz Tb U4 Wl k m q0 u;lia)|].
 split;[unfold resE;destruct b;[discriminate|reflexivity]|].
 split;[unfold resE;destruct b;[destruct xs|];auto|].
 exists e,W',G',t'. split;[exact Me|]. split;[exact Rp'|]. split;[reflexivity|].
 refine (meter_move _ _ _ _ _ _ _ _ _ _ _ (Cost (ex_intro _ W0 (ex_intro _ G0 Rp0))) EqM).
 unfold meter,lin3e757_bound.span,lin3i08_pass.startMeter,m. rewrite Span. (clear; lia).
Qed.
End lin3zg_pinch.

Module lin3v16_one.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e223_cycle lin3e221_blocks lin3e368_origin
 lin3e36_res lin3e83_law lin3e35_kap lin3e96_ind lin3e224_class lin3f01_enter lin3e699_guard lin3e699_pin lin3e478_moves lin3e331_unit lin3e707_train
 lin3f11_walk lin3e216_room lin3e93_sweep lin3e709_walk lin3e707_token lin3e227_relay lin3e223_place lin3e20_zone lin3h05_origin lin3h96_series
 lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3f01_site lin3f01_guard lin3e787_stop
 lin3e700_space lin3f10_guard lin3i05_pinch lin3i05_unit lin3i05_res lin3e758_meter lin3i03_meter lin3i39_walk lin3f14_child.
Local Opaque trailIndex headFits measured.
Theorem one_series n q g :
 let k:=level n in let m:=S n in let i:=20+8*(q+2) in let t:=3+2*(q+2) in
 let h:=18+4*q in let a:=trailIndex k h in let u:=turnsLeft m h in
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 gates k (20+8*q+8) (S (S (3+2*q))) -> ~enables k i t -> lin3f01_guard.tailArith k q lin3e787_stop.CrossOne ->
 (L6K k<=g)%N ->
 seriesW k g t (tailSeed m+1) u (trlO k (i0K k+(a-2)) t g [] (plan k (tailOffset m) (u-1))) /\
 1<=u /\ 2*t+2*u<=cntA m false+2 /\ 4<=a /\ firstIndex false h=i0K k+a /\ 2*h+4<=cntA m false.
Proof.
 intros k m i t h a u Room Count Gt Bad Ar Pay.
 destruct (turn_facts n q Room) as (K & J & E & I0 & _). fold k in K,J,E,I0.
 destruct (index_facts k (18+4*q) 0 I0) as (_ & A4 & Xa & Ei & _).
 replace (18+4*q+0) with h in A4,Xa,Ei by (unfold h;lia). fold a in A4,Xa,Ei.
 assert (Ej:nextEight (20+8*q+8)=i) by (unfold i,nextEight;lia).
 assert (Ed:twoExtra (S (S (3+2*q)))=t) by (unfold t,twoExtra;lia).
 assert (Full:(4*2^pK k<=3840*Yq k (i0K k+(a-2)) (2+t))%Z).
 { rewrite J in Ei. fold i in Ei. replace (i+2*0) with i in Ei by lia.
   unfold largeExp in E. rewrite J in E. fold i t in E.
   pose proof (lin3e134_tok.Yq_i2 k K (i0K k+(a-2)) (2+t) ltac:(unfold lin3e134_tok.expZ;(clear - A4 Ei a i k t; lia))) as B0.
   rewrite Ei in B0.
   assert (U:Yq k i (2+t)=lin3e699_pin.measured k q) by exact (lin3e699_guard.meter_formula k (q+2)).
   rewrite U in B0. cbv beta iota zeta delta [lin3f01_guard.tailArith] in Ar.
   set (y:=lin3e699_pin.measured k q) in *. clearbody y.
   set (Y1:=Yq k (i0K k+(a-2)) (2+t)) in *. clearbody Y1.
   assert (Pos:(0<2^pK k)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
   set (aa:=(2^pK k)%Z) in *. clearbody aa. clear - B0 Ar Pos. lia. }
 pose proof (lin3i39_series.series_one false n q g (proj1 Room)
   ltac:(unfold pairsO;cbn [origin];fold m;lia) Gt) as S1.
 cbv zeta in S1. change (indexO false q) with (20+8*q) in S1. change (countO false q) with (3+2*q) in S1.
 rewrite Ej,Ed in S1.
 destruct (S1 Bad Full Pay) as (Ser & U1 & Sm & _).
 split;[exact Ser|]. split;[exact U1|]. split;[exact Sm|]. split;[exact A4|]. split;[exact Xa|].
 unfold h. lia.
Qed.
Theorem met_one_pinch n q Fb g R src :
 let m:=S n in let k:=level n in let i:=20+8*(q+2) in let t:=3+2*(q+2) in
 let h:=18+4*q in let a:=trailIndex k h in let u:=turnsLeft m h in
 let b:=negb (Nat.even u) in
 Nat.even m=false -> leftCount m=2 ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 gates k (20+8*q+8) (S (S (3+2*q))) -> ~enables k i t ->
 lin3f01_guard.tailArith k q lin3e787_stop.CrossOne -> 4<=u ->
 (L6K k<=g)%N -> (Z.of_N g<=64*p4 (upperP k))%Z ->
 tailAt n (Lres m Fb) h a t g R src ->
 exists dst qe c,src -[tm]->+ dst /\
  qe=sweep_size m+PK k+3+u*(PK k+3)+t /\
  (64<=qe /\ qe+4*PK k+16<=lin3e707_train.ceiling k) /\
  (b=false -> c=lin3e105_skel.rN g) /\
  (c=lin3e105_skel.rN g \/ c=4+lin3e105_skel.rN g mod 2) /\
  lin3i44_pass.enteredM (lin3i08_pass.startMeter m Fb) m b qe c R dst.
Proof.
 intros m k i00 t h a u b Ev Two Room Room2 Gt Bad Ar U4 Pay Cap Start.
 exact (lin3zg_pinch.met_pinch n h a t Fb g R src Ev Two (one_series n q g Room Room2 Gt Bad Ar Pay) U4 Pay Cap Start).
Qed.
End lin3v16_one.

Module lin3v16_three.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law
 lin3e35_kap lin3e92_crossz lin3e96_ind lin3e224_class lin3f01_enter lin3e699_guard lin3e699_pin lin3e478_seed lin3e478_moves lin3e331_unit
 lin3f01_tight lin3e707_train lin3f11_walk lin3f11_trail lin3e216_room lin3e93_sweep lin3e709_walk lin3e707_token lin3e223_place lin3e20_zone
 lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3f01_site lin3f01_guard
 lin3e787_stop lin3e700_space lin3f10_guard lin3i05_pinch lin3i05_unit lin3i05_res lin3e758_meter lin3i03_meter lin3i39_walk lin3f14_child.
Local Opaque trailIndex headFits measured.
Theorem three_series n q g :
 let k:=level n in let m:=S n in let t:=S (3+2*(q+2)) in
 let h:=18+4*q+2 in let a:=trailIndex k h in let u:=turnsLeft m h in
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lin3e787_stop.chooseStop k q=lin3e787_stop.CrossThree -> lin3f01_guard.tailArith k q lin3e787_stop.CrossThree ->
 (L6K k<=g)%N ->
 seriesW k g t (tailSeed m+1) u (trlO k (i0K k+(a-2)) t g [] (plan k (tailOffset m) (u-1))) /\
 1<=u /\ 2*t+2*u<=cntA m false+2 /\ 4<=a /\ firstIndex false h=i0K k+a /\ 2*h+4<=cntA m false.
Proof.
 intros ka m t h a u Room Room2 Stop Ar Pay.
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 fold ka in K,I0,E,J.
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. set (j:=firstIndex false k) in *.
 destruct (index_facts ka k 2 I0) as (_ & A4 & Xa & Ei & _). fold j in Ei.
 change (k+2) with h in A4,Xa,Ei. fold a in A4,Xa,Ei.
 set (i:=i0K ka+(a-2)) in *.
 assert (Ii:i=j+2) by lia.
 assert (U:Yq ka j (2+d)=lin3e699_pin.measured ka q).
 { rewrite J. exact (lin3e699_guard.meter_formula ka (q+2)). }
 unfold largeExp in E.
 assert (I2:forall i c,(0<=lin3e134_tok.expZ i c)%Z -> Yq ka (i+2) c=(256*Yq ka i c)%Z)
   by (intros i' c;apply (lin3e134_tok.Yq_i2 ka K)).
 assert (J1:forall i c,2<=c -> (0<=lin3e134_tok.expZ i (S c))%Z ->
   (256*Yq ka i (S c)=1021*Yq ka i c)%Z) by (intros i' c;apply (lin3e134_tok.Yq_j1 ka K)).
 assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 pose proof (J1 j (2+d) ltac:(clear - d;lia) ltac:(unfold lin3e134_tok.expZ;(clear - A4 J a d j;lia))) as B0.
 change (S (2+d)) with (2+S d) in B0.
 pose proof (I2 j (2+S d) ltac:(unfold lin3e134_tok.expZ;lia)) as A0.
 pose proof (I2 j (2+d) ltac:(unfold lin3e134_tok.expZ;lia)) as A1.
 pose proof (lin3e134_tok.Yq_pos ka K j (2+d) ltac:(clear - d;lia) ltac:(unfold lin3e134_tok.expZ;(clear - A4 J a d j;lia))) as Yp.
 rewrite <-Ii in A0,A1. change (S d) with t in A0,B0.
 assert (Ex:expOK i (2+t)) by (unfold expOK,t;lia).
 assert (Low:(160*1021*lin3e699_pin.measured ka q<2^pK ka<=5*256*1021*lin3e699_pin.measured ka q)%Z).
 { unfold lin3e787_stop.chooseStop in Stop. cbv zeta in Stop.
   repeat (match type of Stop with context[Z.leb ?x ?y]=>destruct (Z.leb_spec x y) end;
     try discriminate). lia. }
 cbv beta iota zeta delta [lin3f01_guard.tailArith] in Ar.
 assert (M:m+3=ka) by (unfold m,ka,level;lia).
 assert (N:2*h+4<=cntA m false) by (unfold h;lia).
 destruct (turns_spec m h N) as (Up & L). fold u in Up,L.
 assert (Z:cntA m false=i0K ka+a+2*u+leftCount m)
   by (unfold firstIndex,origin in Xa;(clear - A4 Ei J L a h i j k ka m u;lia)).
 pose proof (align_last m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_cases m) as (B & D). rewrite M in D.
 assert (T1:1<=t) by (unfold t;(clear - d;lia)).
 split;[|split;[exact Up|split;[unfold firstIndex,origin in Xa;unfold j,firstIndex,origin in Ii;unfold t,d;(clear - A4 E J L M a d h j k ka m u;lia)|
   split;[exact A4|split;[exact Xa|exact N]]]]].
 destruct u as [|v] eqn:Eu;[lia|]. replace (S v-1) with v by (clear - A4 a;lia).
 assert (Tight:(2^pK ka<=1280*Yq ka i (2+t))%Z) by lia.
 pose proof (count_tight ka i t _ _ v B D Ex H Tight) as Ct.
 assert (Sl:firstCount ka (tailOffset m) (tailSeed m) v+2<=t \/
            firstTag ka (tailOffset m) (tailSeed m) v=None).
 { destruct (le_lt_dec (firstCount ka (tailOffset m) (tailSeed m) v+2) t) as [Le|Lt];[left;exact Le|].
   destruct Ar as [Ar|Ar].
   - assert (E1:expOK i (2+(t-1))) by (unfold expOK,t in *;(clear - A4 Ei J T1 a d i j;lia)).
     assert (Y1:(2^pK ka<=1280*Yq ka i (2+(t-1)))%Z).
     { replace (2+(t-1)) with (2+d) by (unfold t;(clear - A4 a d;lia)). lia. }
     pose proof (count_tight ka i (t-1) _ _ v B D E1 H Y1). clear - A4 H0 Lt a d ka m t;lia.
   - right. destruct (all_schedules ka (tailOffset m) (tailSeed m) v B D) as (_ & (Hx & _) & _).
     unfold firstTag. apply tag_full;[exact Hx|].
     replace (firstCount ka (tailOffset m) (tailSeed m) v+1) with t by (clear - Ct Lt ka m t;lia).
     exact (price_full ka i t (start_at ka (tailOffset m)+8*Z.of_nat v) Ex ltac:(lia) Hx ltac:(lia)). }
 assert (Exp:expOK i (t+1)) by (unfold expOK,t in *;(clear - A4 Ei J T1 a d i j;lia)).
 assert (C:(capK ka<=tokJ ka i (t+1))%Z).
 { apply (proj2 (lin3e134_tok.cross_Y ka ltac:(clear - K ka;lia) i (t+1) ltac:(clear - T1 t;lia)
     ltac:(unfold lin3e134_tok.expZ,expOK,t in *;(clear - Exp d i;lia)))).
   replace (t+1) with (2+d) by (unfold t;(clear - d;lia)). clear - A1 A4 Low U a d i j ka;lia. }
 exact (plan_seriesW ka _ _ v i t g K B D Ct Sl H Exp Pay C).
Qed.
Theorem met_three_pinch n q Fb g R src :
 let m:=S n in let k:=level n in let i:=20+8*(q+2) in let t:=S (3+2*(q+2)) in
 let h:=18+4*q+2 in let a:=trailIndex k h in let u:=turnsLeft m h in
 let b:=negb (Nat.even u) in
 Nat.even m=false -> leftCount m=2 ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lin3e787_stop.chooseStop k q=lin3e787_stop.CrossThree ->
 lin3f01_guard.tailArith k q lin3e787_stop.CrossThree -> 4<=u ->
 (L6K k<=g)%N -> (Z.of_N g<=64*p4 (upperP k))%Z ->
 tailAt n (Lres m Fb) h a t g R src ->
 exists dst qe c,src -[tm]->+ dst /\
  qe=sweep_size m+PK k+3+u*(PK k+3)+t /\
  (64<=qe /\ qe+4*PK k+16<=lin3e707_train.ceiling k) /\
  (b=false -> c=lin3e105_skel.rN g) /\
  (c=lin3e105_skel.rN g \/ c=4+lin3e105_skel.rN g mod 2) /\
  lin3i44_pass.enteredM (lin3i08_pass.startMeter m Fb) m b qe c R dst.
Proof.
 intros m k i00 t h a u b Ev Two Room Room2 Stop Ar U4 Pay Cap Start.
 exact (lin3zg_pinch.met_pinch n h a t Fb g R src Ev Two (three_series n q g Room Room2 Stop Ar Pay) U4 Pay Cap Start).
Qed.
End lin3v16_three.

Module lin3v16_threew.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e37_lean lin3e137_cnt lin3e35_kap lin3e700_space lin3e96_ind lin3e787_stop lin3f01_enter lin3e705_end
 lin3e331_unit lin3f01_trail lin3f01_guard lin3e707_train lin3f10_guard lin3e213_train lin3e216_room lin3f14_child lin3e709_walk lin3e714_reserve
 lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3h96_series lin3h94_fold lin3i03_meter lin3i03_walk lin3i03_lead lin3i39_walk
 lin3e731_render lin3e136_foldv lin3e51_wakef lin3e17_law lin3v04_frozen lin3e93_sweep.
Local Opaque trailIndex headFits lin3e699_pin.measured.
Theorem three_pinch_word n q Fb g cr R Rr src :
 let ka:=level n in let m:=S n in let i:=20+8*(q+2) in let d:=3+2*(q+2) in
 let h:=18+4*q+2 in let a:=trailIndex ka h in let u:=turnsLeft m h in
 let b:=negb (Nat.even u) in let p:=2*PK ka+3 in
 Nat.even m=false -> leftCount m=2 ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lin3e787_stop.chooseStop ka q=lin3e787_stop.CrossThree ->
 lin3f01_guard.tailArith ka q lin3e787_stop.CrossThree ->
 4<=u -> (L6K ka<=g)%N -> (Z.of_N g<=64*p4 (upperP ka))%Z -> lin3e105_skel.rN g=3 ->
 bchk p cr=true -> (p4 (upperP ka)<=Z.of_N (cr-bneed p)<=64*p4 (upperP ka))%Z ->
 den R 0inf=itemV (Bword (PK ka) cr) (den Rr 0inf) ->
 tailAt n (Lres m Fb) h a (S d) g R src ->
 exists dst,src -[tm]->+ dst /\
  metAt (lin3i08_pass.startMeter m Fb) m
   (lin3v04_pass.mergedR (p4 (upperP ka)) b (lin3e456_mar.sweep_size m+3*PK ka+9+u*(PK ka+3)+S d)
     (lin3e105_skel.rN (cr-bneed p))) (den Rr) dst.
Proof.
 intros ka m i d h a u b p Ev Lc Room Count Stop Ar U4 Pay Cap Res Bc (Clo & Chi) HR Start.
 destruct (lin3v16_three.met_three_pinch n q Fb g R src Ev Lc Room Count Stop Ar U4 Pay Cap Start)
   as (mid & qe & c & Run & Sz & (Q64 & Qc) & Cf & Cc & En1).
 fold ka m in Sz,Qc,Cf,Cc,En1. fold h in Sz,Qc,Cf,Cc,En1. fold u in Sz,Qc,Cf,Cc,En1. fold b in Cf,Cc,En1.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (large_scale ka K) as (Big & B1 & B2).
 assert (PKe:PK ka=2*P0K ka+2) by reflexivity.
 assert (UPe:upperP ka=4*PK ka+8) by (unfold upperP,Pnx;lia).
 assert (Cl:lin3e707_train.ceiling ka=16*(P0K ka*P0K ka)+128*P0K ka+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. (clear - ka; lia). }
 set (Qe:=fun e:sst=>lin3v04_pass.mergedR (p4 (upperP ka)) b (qe+p+3) (lin3e105_skel.rN (cr-bneed p)) e).
 assert (St:forall s0,entryR 9 (p4 (upperP (S m+2))) b qe c s0 -> exists ob len e,StepM s0 ob len e /\ Qe e /\
   den R 0inf=ob (den Rr 0inf)).
 { intros s0 Me. change (S m+2) with ka in Me.
   assert (Hc:if b then (c=3 \/ c=5) /\ margin 9 (p4 (upperP ka)) K1 0 qe c s0
            else c=3 /\ margin 9 (p4 (upperP ka)) KE 1 qe c s0).
   { unfold entryR in Me. rewrite Res in Cf,Cc. destruct b.
     - split;[destruct Cc as [E|E];rewrite E;[left|right];reflexivity|exact Me].
     - split;[exact (Cf eq_refl)|exact Me]. }
   assert (Lim:qe+p+1<=lin3e714_train.limit (upperP ka)).
   { unfold lin3e714_train.limit. rewrite Nat.pow_2_r,UPe. unfold p. rewrite PKe in *. (clear - Big Cl Q64 Qc ka; nia). }
   assert (Qc2:qe+p+1<=(4*P0K ka+16)^2).
   { rewrite Nat.pow_2_r. unfold p. rewrite PKe in *. (clear - Big Cl Qc Res UPe ka; nia). }
   pose proof (small_cost (P0K ka) qe ltac:((clear - Big ka; lia)) ltac:((clear - Qc2 ka p; lia))) as V0.
   pose proof (small_cost (P0K ka) (qe+p) ltac:((clear - Big ka; lia)) ltac:(clear - Qc2 ka p;lia)) as V1.
   pose proof (small_cost (P0K ka) (qe+p+1) ltac:((clear - Big ka; lia)) ltac:((clear - Qc2 ka p; lia))) as V2.
   pose proof (LpN_Z p) as Lz. rewrite <-p4_eq,fourS in Lz.
   pose proof (compare_p4 (P0K ka) p ltac:(unfold p;(clear - Big PKe ka;lia))) as Cp.
   pose proof (compare_p4 p (upperP ka) ltac:(unfold p;(clear - Big PKe UPe ka; lia))) as Cu.
   destruct (frozen_entry 9 (upperP ka) (PK ka) b qe c s0 cr
     ltac:(unfold rOK;(clear; (clear; lia))) ltac:((clear - Big PKe UPe ka; lia)) ltac:(fold p;(clear - Big PKe UPe ka p; lia)) ltac:((clear - Big PKe Sz U4 h ka m u; lia)) ltac:(fold p;exact Lim)
     ltac:(fold p;(clear - B1 Cp Lz V0 ka p; lia)) ltac:(fold p;(clear - B1 Cp Cu Lz ka p; lia)) Bc ltac:(fold p;(clear - B1 Clo Cp Cu V1 ka p; lia)) ltac:(fold p;(clear - B1 Chi Clo Cp Cu V2 ka p; lia)) Hc) as (e & E & Mf).
   fold p in Mf.
   do 2 eexists. exists e. split;[exact (vitemVM_ok _ _ _ E)|]. split.
   - unfold Qe,lin3v04_pass.mergedR. destruct b;exact Mf.
   - exact HR. }
 destruct (met_step _ m _ Qe _ (den Rr) mid St En1) as (dst & R4 & Md).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R4)|].
 unfold Qe in Md.
 replace (lin3e456_mar.sweep_size m+3*PK ka+9+u*(PK ka+3)+S d) with (qe+p+3) by (rewrite Sz;unfold p,d;(clear - ka m u; lia)).
 exact Md.
Qed.
Theorem three_trailS n q Fb g cr R Rr :
 let ka:=level n in let m:=S n in let i:=20+8*(q+2) in let d:=3+2*(q+2) in
 let h:=18+4*q+2 in let a:=trailIndex ka h in let u:=turnsLeft m h in
 let b:=Nat.even u in let p:=2*PK ka+3 in
 Nat.even m=true -> leftCount m=1 ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lin3e787_stop.chooseStop ka q=lin3e787_stop.CrossThree ->
 lin3f01_guard.tailArith ka q lin3e787_stop.CrossThree ->
 4<=u -> (L6K ka<=g)%N -> (Z.of_N g<=64*p4 (upperP ka))%Z -> lin3e105_skel.rN g=3 ->
 bchk p cr=true -> (p4 (upperP ka)<=Z.of_N (cr-bneed p)<=64*p4 (upperP ka))%Z ->
 den R 0inf=itemV (Bword (PK ka) cr) (den Rr 0inf) ->
 forall d0,frontP m Fb d0 ->
 exists obj len e,StepM d0 obj len e /\
  lin3v04_pass.mergedR (p4 (upperP ka)) b (3*PK ka+10+u*(PK ka+3)+S d) (lin3e105_skel.rN (cr-bneed p)) e /\
  den (rearRunsO false n h a (S d) g R) 0inf=obj (den Rr 0inf).
Proof.
 intros ka m i d h a u b p Ev Lc Room Count Stop Ar U4 Pay Cap Res Bc (Clo & Chi) HR d0 [P D0].
 change (S m+2) with ka in D0.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (lin3v16_three.three_series n q g Room Count Stop Ar Pay) as (Ser & U1 & Sm & _).
 fold ka m i d h a u in Ser,Sm.
 pose proof (count_smallO false n) as Cs. fold m ka in Cs.
 assert (Ts:tailSeed m=2) by (unfold tailSeed;rewrite Ev,Lc;reflexivity).
 rewrite Ts in Ser.
 destruct (large_scale ka K) as (Big & B1 & B2).
 assert (R8:rOK 8) by (unfold rOK;lia).
 assert (R9:rOK (8+1)) by (unfold rOK;lia).
 assert (Ub:u<=P0K ka) by lia. assert (Tb:S d<=P0K ka) by lia.
 assert (PKe:PK ka=2*P0K ka+2) by reflexivity.
 assert (Mu:u*(PK ka+3)<=P0K ka*(2*P0K ka+5)).
 { rewrite PKe. pose proof (Nat.mul_le_mono_r _ _ (2*P0K ka+2+3) Ub). lia. }
 assert (Cl:lin3e707_train.ceiling ka=16*(P0K ka*P0K ka)+128*P0K ka+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 assert (Sq:211*P0K ka<=P0K ka*P0K ka) by (apply Nat.mul_le_mono_r;lia).
 assert (Mv:P0K ka*(2*P0K ka+5)=2*(P0K ka*P0K ka)+5*P0K ka) by (clear - ka;lia).
 assert (Mu4:4*(PK ka+3)<=u*(PK ka+3)) by (apply Nat.mul_le_mono_r;exact U4).
 pose proof (snug_r _ _ _ _ _ _ D0) as D1.
 destruct (series_walkR 8 ka g (S d) _ u _ R8 K Ser false (PK ka+7) d0
   ltac:(clear - Big PKe ka;lia) ltac:(clear - Big Cl Count Cs Mu PKe d ka m u;lia) D1) as (d1 & w1 & xs & obj & len & Step & Lv & W0 & Bx & _ & I & Eq).
 change (lastSide false u) with b in Lv,I.
 assert (Up:(p4 (PK ka)<=p4 (upperP ka))%Z).
 { apply compare_p4. unfold upperP,Pnx. (clear - Big PKe ka; lia). }
 pose proof (proj1 (proj1 (last_gap ka K))) as Glo.
 assert (UPe:upperP ka=4*PK ka+8) by (unfold upperP,Pnx;lia).
 destruct (gap_entryR 8 ka b w1 xs g (p4 (upperP ka)) d1 R8 R9 K ltac:((clear - Big PKe U4 UPe W0 h ka m u; lia)) ltac:(destruct b;(clear - Big Cl Count Cs I Mu PKe UPe d ka m u; lia)) Bx Up
   (lift_ok 8 (upperP ka) w1 R8 ltac:((clear - Big Mu4 PKe U4 UPe W0 h ka m u; lia)))
   ltac:((clear - B1 B2 Cap Clo Glo Pay Up ka p; lia)) Lv) as (e1 & V4 & Me).
 set (qe:=w1+length xs+(if b then 0 else 1)) in *.
 assert (Qe:qe+3=PK ka+7+u*(PK ka+3)+S d) by (unfold qe;destruct b;(clear - B1 B2 Clo I Up d ka p u; lia)).
 set (c:=resE b xs g) in *.
 assert (Hc:if b then (c=3 \/ c=5) /\ margin 9 (p4 (upperP ka)) K1 0 qe c e1
            else c=3 /\ margin 9 (p4 (upperP ka)) KE 1 qe c e1).
 { unfold c,resE,entryR in *. rewrite Res in *. destruct b;[split;[destruct xs;auto|exact Me]|split;[reflexivity|exact Me]]. }
 assert (Lim:qe+p+1<=lin3e714_train.limit (upperP ka)).
 { unfold lin3e714_train.limit. rewrite Nat.pow_2_r,UPe. unfold p. rewrite PKe in *. (clear - Big Cl Count Cs Mu Mu4 Qe Sm Sq U4 d h ka m qe u; nia). }
 assert (Qc:qe+p+1<=(4*P0K ka+16)^2).
 { rewrite Nat.pow_2_r. unfold p. rewrite PKe in *. (clear - Big Cl Count Cs Lim Mu PKe Qe Sq UPe d h ka m p qe u; nia). }
 pose proof (small_cost (P0K ka) qe ltac:(clear - Big ka;lia) ltac:(clear - Big PKe Qc ka p qe;lia)) as V0.
 pose proof (small_cost (P0K ka) (qe+p) ltac:(clear - Big ka;lia) ltac:(clear - Qc ka p qe;lia)) as V1.
 pose proof (small_cost (P0K ka) (qe+p+1) ltac:(clear - Big ka;lia) ltac:(clear - Qc ka p qe;lia)) as V2.
 pose proof (LpN_Z p) as Lz. rewrite <-p4_eq,fourS in Lz.
 pose proof (compare_p4 (P0K ka) p ltac:(unfold p;lia)) as Cp.
 pose proof (compare_p4 p (upperP ka) ltac:(unfold p;lia)) as Cu.
 destruct (frozen_entry 9 (upperP ka) (PK ka) b qe c e1 cr
   ltac:(unfold rOK;(clear; lia)) ltac:((clear - Big PKe UPe ka; lia)) ltac:(fold p;(clear - Big PKe UPe ka p; lia)) ltac:((clear - Big PKe Qe U4 d h ka m qe u; lia)) ltac:(fold p;exact Lim)
   ltac:(fold p;(clear - B1 B2 Clo Cp Lz Up V0 ka p qe; lia)) ltac:(fold p;(clear - B1 B2 Cu Lz Up ka p; lia)) Bc ltac:(fold p;(clear - B1 B2 Clo Up V1 ka p qe; lia)) ltac:(fold p;(clear - B1 B2 Chi Clo Up V2 ka p qe; lia)) Hc) as (e & E & Mf).
 fold p in Mf.
 pose proof (StepM_trans _ _ _ _ _ _ _ Step
   (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V4) (vitemVM_ok _ _ _ E))) as Run.
 do 2 eexists. exists e.
 split;[exact Run|]. split.
 - unfold lin3v04_pass.mergedR. replace (3*PK ka+10+u*(PK ka+3)+S d) with (qe+p+3) by (unfold p;(clear - Qe d ka qe u;lia)).
   destruct b;exact Mf.
 - symmetry. cbv beta. rewrite <-HR,<-markers,<-(Eq R). reflexivity.
Qed.
End lin3v16_threew.

Module lin3v16_threes.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e134_tok lin3e137_cnt lin3e223_token lin3e224_rear lin3e308_test lin3e368_origin lin3e92_inv
 lin3e83_law lin3e35_kap lin3e91_chain lin3e699_pin lin3e699_guard lin3e20_zone lin3e223_place lin3e456_mar lin3e705_end lin3f01_site lin3f01_guard
 lin3e787_stop lin3e700_space lin3e712_rest lin3i05_law lin3i08_pass lin3h94_fold lin3i16_three lin3i03_meter lin3i03_lead lin3i03_fold
 lin3e731_render lin3e136_foldv lin3e51_wakef lin3f15_child lin3e220_choice lin3v04_pass lin3e93_sweep.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits measured previousGaps.
Theorem three_price n q s mm :
 let k:=level n in
 6<=k -> lastTurn k=q -> chooseStop k q=CrossThree ->
 carryData k (20+8*q+8) (S (S (3+2*q))) s mm ->
 let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in let p:=2*PK k+3 in
 let g:=N.of_nat (countM k (j+2) (2+S d)+3) in
 let cr:=N.of_nat (residueM k (j+2) (2+S d) (lowerGap k j d (bigToken s mm))) in
 lin3e105_skel.rN g=3 /\ (Z.of_N g<=64*p4 (upperP k))%Z /\
 bchk p cr=true /\ (p4 (upperP k)<=Z.of_N (cr-bneed p)<=64*p4 (upperP k))%Z /\
 lin3e105_skel.rN (cr-bneed p)=3.
Proof.
 intros k K7 Last Stop CD. subst q.
 assert (K:3<=k) by lia.
 pose proof (room_to_cross n K7) as Room. fold k in Room.
 destruct (turn_facts n _ Room) as (_ & J & E & _). fold k in J,E.
 pose proof (proj1 Room) as Fd.
 pose proof (lin3f16_gates.previous_gates k _ K7 eq_refl Fd) as G.
 destruct (lin3f16_price.carried_token k _ _ s mm K G CD) as (T & T3).
 pose proof (four_valid _ _ _ E) as V.
 pose proof (stop_exact k _ K7 eq_refl) as Test. rewrite Stop in Test.
 rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test. destruct Test as (One & Pay & _).
 pose proof (proj1 Pay) as Two.
 assert (Low:(160*(1021*measured k (lastTurn k))<2^pK k)%Z).
 { unfold chooseStop in Stop. cbv zeta in Stop.
   repeat (match type of Stop with context[Z.leb ?x ?y]=>destruct (Z.leb_spec x y) end;
     try discriminate). lia. }
 assert (Def:(15*lin3e701_range.deficit k (firstIndex false (18+4*lastTurn k)+2) (2+S (3+2*(lastTurn k+2)))
   <=352*4^Z.of_nat (PK k))%Z).
 { destruct (lin3v04_band.pair_two_price k K7) as [Ex Y]. cbv zeta in Ex,Y.
   destruct (lin3v04_band.deficit_Y k (firstIndex false (18+4*lastTurn k)+2) (2+S (3+2*(lastTurn k+2))) K ltac:(lia) Ex) as (z & Z0 & U & H3 & H4). cbv zeta in H3,H4.
   rewrite H4. rewrite Z0 in Y. rewrite <-Y in Low.
   exact (lin3v04_band.edge_full _ _ z _ (proj1 (lin3e134_tok.A_big k ltac:(clear - K k;lia))) (lin3e134_tok.u_le k ltac:(clear - K k;lia)) U H3
     ltac:(clear - H3 Low Y k;lia)). }
 cbv zeta.
 set (j:=firstIndex false (18+4*lastTurn k)) in *. set (d:=3+2*(lastTurn k+2)) in *.
 assert (V2:valOKh k (j+2) (2+S d)) by (apply V;lia).
 destruct (lin3v04_gain.gain_res k (j+2) (S d) K V2 (proj2 Two)) as (G3 & _ & GU).
 destruct (lin3v08_bill.full_price k j d (bigToken s mm) K T T3 One Two V2 Def) as (Bc & Cr & Res).
 exact (conj G3 (conj (GU Def) (conj Bc (conj Cr Res)))).
Qed.
Theorem three_exit_pinch n q rear src :
 let m:=S n in let k:=level n in let d:=3+2*(q+2) in
 let h:=18+4*q+2 in let u:=turnsLeft m h in let b:=negb (Nat.even u) in
 k mod 4=2 -> 6<=k -> lastTurn k=q -> chooseStop k q=CrossThree -> lin3f01_guard.tailArith k q CrossThree ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false -> 4<=u ->
 tailSite n q rear CrossThree src ->
 exists dst,src -[tm]->+ dst /\
  metAt (lin3i08_pass.startMeter m (Fb1R m)) m
   (mergedR (p4 (upperP k)) b (lin3e456_mar.sweep_size m+3*PK k+9+u*(PK k+3)+S d) 3)
   (den (trailRuns (previousGaps k q) rear)) dst.
Proof.
 intros m k d h u b K4 K7 Last Stop Ar Room Room2 U4 (h' & a & t & g & R & TD & Pay & At).
 set (p:=2*PK k+3).
 destruct (lin3i05_law.two_left n K4) as (Ev & Two). fold m in Ev,Two.
 destruct TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & HR).
 destruct (three_price n q s mm K7 Last Stop CD) as (Rg & Cg & Bc & Cr & Res).
 cbv zeta in Rg,Cg,Bc,Cr,Res. fold k in Rg,Cg,Bc,Cr,Res. fold d in Rg,Cg,Bc,Cr,Res,HR,Hg,Ht.
 set (j:=firstIndex false (18+4*q)) in *.
 set (w:=lowerGap k j d (bigToken s mm)) in *.
 set (O:=trailRuns (previousGaps k q) rear) in *.
 replace (S (S (18+4*q))) with h in Hh by (unfold h;lia).
 subst h' t.
 change (S (2+d)) with (2+S d) in Hg. rewrite <-Hg in Rg,Cg.
 assert (HI:den R 0inf=itemV (Bword (PK k) (N.of_nat (residueM k (j+2) (2+S d) w))) (den O 0inf)).
 { rewrite HR. exact (older_item k _ O). }
 rewrite Ea in At.
 pose proof (lin3v16_threew.three_pinch_word n q (Fb1R m) g _ R O src Ev Two Room Room2 Stop Ar U4 Pay Cg Rg Bc Cr HI At) as T.
 cbv zeta in T. fold k m in T. fold p in Res. fold p in T. rewrite Res in T. exact T.
Qed.
Theorem three_exit_fold n q rear src :
 let m:=S n in let k:=level n in let d:=3+2*(q+2) in
 let h:=18+4*q+2 in let u:=turnsLeft m h in let b:=Nat.even u in
 k mod 4=3 -> 6<=k -> lastTurn k=q -> chooseStop k q=CrossThree -> lin3f01_guard.tailArith k q CrossThree ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false -> 4<=u ->
 tailSite n q rear CrossThree src ->
 exists dst,src -[tm]->+ dst /\
  metAt (lin3e395_band.initial_width m (Fb1R m)) m
   (mergedR (p4 (upperP k)) b (3*PK k+10+u*(PK k+3)+S d) 3)
   (den (trailRuns (previousGaps k q) rear)) dst.
Proof.
 intros m k d h u b K4 K7 Last Stop Ar Room Room2 U4 (h' & a & t & g & R & TD & Pay & At).
 set (p:=2*PK k+3).
 destruct (three_left n K4) as (Ev & One). fold m in Ev,One.
 destruct (turn_facts n q Room) as (_ & J & _ & I0 & _). fold k in J,I0.
 destruct (index_facts k (18+4*q) 2 I0) as (_ & A4 & Xa & _ & _).
 fold h in A4,Xa.
 destruct TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & HR).
 destruct (three_price n q s mm K7 Last Stop CD) as (Rg & Cg & Bc & Cr & Res).
 cbv zeta in Rg,Cg,Bc,Cr,Res. fold k in Rg,Cg,Bc,Cr,Res. fold d in Rg,Cg,Bc,Cr,Res,HR,Hg,Ht.
 set (j:=firstIndex false (18+4*q)) in *.
 set (w:=lowerGap k j d (bigToken s mm)) in *.
 set (O:=trailRuns (previousGaps k q) rear) in *.
 replace (S (S (18+4*q))) with h in Hh by (unfold h;lia).
 subst h' t.
 change (S (2+d)) with (2+S d) in Hg. rewrite <-Hg in Rg,Cg.
 assert (N0:2*h+4<=cntA m false) by (unfold h;lia).
 rewrite <-Ea in Xa.
 destruct (met_final_foldO false n (Fb1R m) h a (S d) g R src Ev One Xa N0 At) as (c2 & R2 & F).
 destruct (met_pass_frontO false n (Fb1R m) h a (S d) g R c2 Ev One F) as (mid & R3 & Fr).
 assert (HI:den R 0inf=itemV (Bword (PK k) (N.of_nat (residueM k (j+2) (2+S d) w))) (den O 0inf)).
 { rewrite HR. exact (older_item k _ O). }
 set (Qe:=fun e:sst=>mergedR (p4 (upperP k)) b (3*PK k+10+u*(PK k+3)+S d) 3 e).
 assert (St:forall s0,frontP m (Fb1R m) s0 -> exists ob len e,StepM s0 ob len e /\ Qe e /\
   den (rearRunsO false n h a (S d) g R) 0inf=ob (den O 0inf)).
 { intros s0 F0. rewrite Ea. unfold Qe.
   pose proof (lin3v16_threew.three_trailS n q (Fb1R m) g _ R O Ev One Room Room2 Stop Ar U4 Pay Cg Rg Bc Cr HI s0 F0) as T.
   cbv zeta in T. fold k in T. fold p in Res. fold p in T. rewrite Res in T. exact T. }
 destruct (met_step _ m (frontP m (Fb1R m)) Qe _ (den O) mid St Fr) as (dst & R4 & Md).
 exists dst.
 split;[exact (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ R2 R3) R4)|exact Md].
Qed.
End lin3v16_threes.

Module lin3v16_fold4.
(* CrossFour on the fold with a lean head: the closing gap and the frozen word behind it (four_rear), the register's pass over the trail (four_trailS)
   and the exit into the next level's shape (four_exit_fold). *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e712_rest lin3e37_lean lin3e137_cnt lin3e213_pair lin3e222_pair lin3e223_token lin3e223_cycle
 lin3e368_origin lin3e35_kap lin3e700_space lin3e91_chain lin3f01_enter lin3e699_guard lin3e705_end lin3e331_unit lin3e707_train lin3f10_guard
 lin3f11_child lin3e213_train lin3e216_room lin3e123_tg lin3f14_child lin3e709_walk lin3e714_reserve lin3e707_token lin3e707_cost lin3e223_place
 lin3e20_zone lin3h96_series lin3h94_fold lin3h96_walk lin3i03_meter lin3i03_walk lin3i03_fold lin3i03_lead lin3i39_walk lin3e17_law lin3e93_sweep
 lin3f14_gap lin3f15_child lin3f16_price lin3f12_gap lin3f13_dead lin3f01_site lin3f01_guard lin3e787_stop.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Lemma four_rear n q rear h a t g R :
 let k:=level n in
 6<=k -> partialSpace n q -> lastTurn k=q -> chooseStop k q=CrossFour ->
 tailData n q rear CrossFour h a t g R ->
 exists w cr,g=L6K k /\
  (256*(p4 (PK k)*p4 (PK k))<=Z.of_nat w<=2048*(p4 (PK k)*p4 (PK k)))%Z /\ (Z.of_nat w mod 4=3)%Z /\
  rearPrice k cr /\ lin3e105_skel.rN (N.of_nat cr-lin3e51_wakef.bneed (2*PK k+3))%N=3 /\
  R=trainRuns (PK k) w (olderRuns k cr (trailRuns (previousGaps k q) rear)).
Proof.
 intros k K7 Room Last Stop TD. assert (K:3<=k) by lia.
 destruct TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & HR).
 set (j:=firstIndex false (18+4*q)) in *. set (d:=3+2*(q+2)) in *.
 pose proof (stop_exact k q K7 Last) as St. rewrite Stop in St.
 destruct St as (_ & Pay2 & Three & _).
 replace (20+8*(q+2)) with j in Pay2,Three by (unfold j,firstIndex,origin;lia).
 fold d in Pay2,Three.
 destruct (cycle_band k j d K Pay2 Three) as (G12 & G3).
 destruct (rear_price k q s mm K7 Last (proj1 Room) Stop CD) as (Bc & Rs).
 cbv zeta in Bc,Rs. fold j d in Bc,Rs.
 exists (produced k j d),(cycleRear k j d (lowerGap k j d (bigToken s mm))).
 split;[rewrite Hg;apply six_gap|]. split;[exact G12|]. split;[exact G3|].
 split;[exact Bc|]. split;[exact Rs|exact HR].
Qed.
Theorem four_trailS n q rear Fb h a t g R :
 let k:=level n in let m:=S n in let u:=turnsLeft m h in
 Nat.even m=true -> leftCount m=1 -> 6<=k ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lastTurn k=q -> chooseStop k q=CrossFour -> tailArith k q CrossFour ->
 4<=u ->
 tailData n q rear CrossFour h a t g R ->
 forall d0,frontP m Fb d0 ->
 exists obj len e,StepM d0 obj len e /\
  lin3e714_reserve.margin 9 (p4 (upperP k)) K1 0 (4*PK k+12+u*(PK k+3)+t) 3 e /\
  den (rearRunsO false n h a t g R) 0inf=obj (den (trailRuns (previousGaps k q) rear) 0inf).
Proof.
 intros k m u Ev Lc K7 Room Room2 Last Stop Ar U4 TD.
 destruct (four_rear n q rear h a t g R K7 Room Last Stop TD) as (w & cr & Hg & G12 & G3 & Bc & Rs & HR).
 destruct (lin3f11_child.four_series n q rear h a t g R Room Room2 Stop Ar TD ltac:(rewrite Hg;apply N.le_refl)) as (Ser & T1 & Sm).
 apply (fun H => Nat.le_trans _ _ (cntA (S n) false+2) H (Nat.le_add_r _ 2)) in Sm.
 rewrite Hg in Ser |- *. rewrite HR.
 exact (lin3v20_trail4.four_trailO false n Fb h a t w cr _ Ev Lc K7 Ser T1 Sm U4 G12 G3 Bc Rs).
Qed.
Theorem four_exit_fold n q rear src :
 let m:=S n in let k:=level n in let u:=turnsLeft m (18+4*q+3) in
 k mod 4=3 -> 6<=k -> lastTurn k=q -> chooseStop k q=CrossFour -> tailArith k q CrossFour ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false -> 4<=u ->
 tailSite n q rear CrossFour src ->
 exists dst,src -[tm]->+ dst /\
  lin3i44_pass.enteredM (lin3e395_band.initial_width m (Fb1R m)) m true
   (4*PK k+12+u*(PK k+3)+S (S (3+2*(q+2)))) 3 (trailRuns (previousGaps k q) rear) dst.
Proof.
 intros m k u K4 K7 Last Stop Ar Room Room2 U4 (h & a & t & g & R & TD & Pay & At). subst u.
 destruct (lin3i16_three.three_left n K4) as (Ev & One). fold m in Ev,One.
 destruct (turn_facts n q Room) as (_ & J & _ & I0 & _). fold k in J,I0.
 destruct (index_facts k (18+4*q) 3 I0) as (_ & A4 & Xa & _ & _).
 pose proof TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & _).
 replace (18+4*q+3) with h in * by lia.
 assert (N0:2*h+4<=cntA m false) by lia.
 rewrite <-Ea in Xa.
 destruct (met_final_foldO false n (Fb1R m) h a t g R src Ev One Xa N0 At) as (c2 & R2 & F).
 destruct (met_pass_frontO false n (Fb1R m) h a t g R c2 Ev One F) as (mid & R3 & Fr).
 set (O:=trailRuns (previousGaps k q) rear) in *.
 set (Qe:=fun e:sst=>lin3i39_walk.entryR 9 (p4 (upperP (S m+2))) true (4*PK k+12+turnsLeft m h*(PK k+3)+S (S (3+2*(q+2)))) 3 e).
 assert (St:forall s0,frontP m (Fb1R m) s0 -> exists ob len e,StepM s0 ob len e /\ Qe e /\
   den (rearRunsO false n h a t g R) 0inf=ob (den O 0inf)).
 { intros s0 F0. unfold Qe,lin3i39_walk.entryR. change (S m+2) with k. rewrite <-Ht.
   exact (four_trailS n q rear (Fb1R m) h a t g R Ev One K7 Room Room2 Last Stop Ar U4 TD s0 F0). }
 destruct (met_step _ m (frontP m (Fb1R m)) Qe _ (den O) mid St Fr) as (dst & R4 & Md).
 exists dst.
 split;[exact (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ R2 R3) R4)|exact Md].
Qed.
End lin3v16_fold4.

Module lin3w59_series.
Import lin3e221_loop lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e308_test lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law
 lin3e700_space lin3e92_crossz lin3e224_class lin3e787_stop lin3f01_enter lin3e699_pin lin3e478_moves lin3e705_end lin3e705_price lin3f01_tight
 lin3f11_walk lin3f11_trail lin3e705_gate lin3e308_gate lin3f01_site.
Local Opaque trailIndex lin3f01_trail.headFits measured.
Theorem switch_series n q g :
 let k:=level n in let m:=S n in
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 stopSpec k (20+8*(q+2)) (3+2*(q+2)) MergeFour -> (L6K k<=g)%N ->
 seriesW k g (S (tailWait q)) (tailSeed m+1) (turnsLeft m (tailPairs q))
   (trlO k (i0K k+(tailBase k q-2)) (S (tailWait q)) g [] (plan k (tailOffset m) (turnsLeft m (tailPairs q)-1))) /\
 1<=S (tailWait q) /\ 2*S (tailWait q)+2*turnsLeft m (tailPairs q)<=cntA m false+2 /\
 1<=turnsLeft m (tailPairs q) /\
 4<=tailBase k q /\ firstIndex false (tailPairs q)=i0K k+tailBase k q /\ 2*tailPairs q+4<=cntA m false.
Proof.
 intros k m Room Count Test Pay.
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & _).
 fold k in K,J,E,I0,F.
 pose proof (four_valid _ _ _ E) as Vf. rewrite J in Vf.
 destruct (index_facts k (18+4*q) 4 I0) as (_ & A4 & X & Ei & Ea).
 cbv beta iota zeta delta [stopSpec fourthFailure] in Test.
 destruct Test as (_ & _ & _ & Four & NoPay).
 assert (V:valOKh k (20+8*(q+2)+6) (2+S (S (3+2*(q+2))))) by (apply Vf;lia).
 assert (Ex3:expOK (20+8*(q+2)+6) (2+S (S (S (3+2*(q+2)))))).
 { unfold largeExp in E. unfold expOK. rewrite J in E. lia. }
 unfold tailPairs,tailBase,tailWait in *.
 replace (18+4*S q) with (18+4*q+4) in * by lia.
 set (h:=18+4*q+4) in *. set (a:=pairBase k false (18+4*q)+10) in *.
 set (t:=S (S (3+2*(q+2)))) in *.
 assert (Ea':trailIndex k h=a) by (unfold a;(clear - A4 Ea h k;lia)).
 rewrite Ea' in A4,X,Ei.
 assert (Ej:i0K k+(a-2)=20+8*(q+2)+6) by lia.
 assert (Exp:expOK (i0K k+(a-2)) (2+S t)) by (rewrite Ej;exact Ex3).
 assert (P160:(2^pK k<=160*Yq k (20+8*(q+2)+6) (2+t))%Z).
 { pose proof (proj2 (merge_amount k (20+8*(q+2)+6) t K V)) as M.
   unfold lin3e308_gate.amount in M.
   destruct (Z_lt_le_dec (160*Yq k (20+8*(q+2)+6) (2+t)) (2^pK k)) as [Lt|Le];[exfalso;exact (NoPay (M Lt))|exact Le]. }
 pose proof (lin3e134_tok.Yq_j1 k K (20+8*(q+2)+6) (2+t) ltac:(clear - t;lia)
   ltac:(unfold lin3e134_tok.expZ;unfold expOK in Ex3;unfold t;(clear - A4 a t;lia))) as Y1.
 change (S (2+t)) with (2+S t) in Y1.
 assert (P2:(2^pK k<=160*Yq k (i0K k+(a-2)) (2+S t))%Z).
 { rewrite Ej. assert (Pos:(0<=Yq k (20+8*(q+2)+6) (2+t))%Z).
   { pose proof (Z.pow_pos_nonneg 2 (pK k) ltac:(clear;lia) ltac:(unfold pK;(clear - k;lia))). lia. }
   lia. }
 assert (Cap:(capK k<=tokJ k (i0K k+(a-2)) (S t+1))%Z).
 { rewrite Ej. replace (S t+1) with (2+t) by lia. exact (proj2 Four). }
 assert (N:2*h+4<=cntA m false) by (unfold h;lia).
 assert (M:m+3=k) by (unfold m,k,level;lia).
 destruct (turns_spec m h N) as (Up & L).
 set (u:=turnsLeft m h) in *.
 assert (Z:cntA m false=i0K k+a+2*u+leftCount m)
   by (unfold firstIndex,origin in X;lia).
 assert (T1:1<=S t) by lia.
 assert (Sm:2*S t+2*u<=cntA m false+2) by (unfold t;lia).
 set (i:=i0K k+(a-2)) in *.
 pose proof (align_last m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_cases m) as (B & D). rewrite M in D.
 assert (Pos:(0<2^pK k)%Z) by (apply Z.pow_pos_nonneg;unfold pK;(clear - k;lia)).
 split;[|split;[exact T1|split;[exact Sm|split;[exact Up|split;[exact A4|split;[exact X|exact N]]]]]].
 clearbody u. destruct u as [|v];[(clear - Up i k m t;lia)|]. replace (S v-1) with v by (clear - A4 a;lia).
 assert (Tight:(2^pK k<=1280*Yq k i (2+S t))%Z) by lia.
 pose proof (count_tight k i (S t) _ _ v B D Exp H Tight) as Ct.
 assert (Sl:firstCount k (tailOffset m) (tailSeed m) v+2<=S t).
 { unfold firstCount. exact (count_room k i (S t) _ _ v B D T1 Exp H P2). }
 assert (Ex1:expOK i (S t+1)) by (unfold expOK in *;lia).
 exact (plan_seriesW k _ _ v i (S t) g K B D Ct (or_introl Sl) H Ex1 Pay Cap).
Qed.
End lin3w59_series.

Module lin3w59_pinchs.
(* The MergeFour stop of the pinch when the merge leaves a shorter child: the metered pass over the trail (met_switch_pinch). *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e37_lean lin3e137_cnt lin3e36_res lin3e35_kap lin3e96_ind lin3e478_moves lin3e331_unit lin3e707_train
 lin3e216_room lin3e93_sweep lin3e709_walk lin3e707_token lin3e223_place lin3e20_zone lin3h96_series lin3e196_train lin3e455_op lin3e456_mar
 lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3e787_stop lin3e700_space lin3f10_guard lin3i05_pinch lin3i05_unit lin3i05_res
 lin3e758_meter lin3i03_meter lin3i39_walk lin3e705_gate lin3f14_child.
Local Opaque lin3f01_enter.trailIndex headFits lin3e699_pin.measured.
Theorem met_switch_pinch n q Fb g R src :
 let m:=S n in let k:=level n in let i:=20+8*(q+2) in let t:=S (tailWait q) in
 let h:=tailPairs q in let a:=tailBase k q in let u:=turnsLeft m h in
 let b:=negb (Nat.even u) in
 Nat.even m=false -> leftCount m=2 ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 stopSpec k i (3+2*(q+2)) MergeFour -> 4<=u ->
 (L6K k<=g)%N -> (Z.of_N g<=64*p4 (upperP k))%Z ->
 tailAt n (Lres m Fb) h a t g R src ->
 exists dst qe c,src -[tm]->+ dst /\
  qe=sweep_size m+PK k+3+u*(PK k+3)+t /\
  (64<=qe /\ qe+4*PK k+16<=lin3e707_train.ceiling k) /\
  (b=false -> c=lin3e105_skel.rN g) /\
  (c=lin3e105_skel.rN g \/ c=4+lin3e105_skel.rN g mod 2) /\
  lin3i44_pass.enteredM (lin3i08_pass.startMeter m Fb) m b qe c R dst.
Proof.
 intros m k i00 t h a u b Ev Two Room Room2 Test U4 Pay Cap Start.
 destruct (lin3w59_series.switch_series n q g Room Room2 Test Pay) as (Ser & _ & Sm & U1 & X).
 exact (lin3zg_pinch.met_pinch n h a t Fb g R src Ev Two (conj Ser (conj U1 (conj Sm X))) U4 Pay Cap Start).
Qed.
End lin3w59_pinchs.
