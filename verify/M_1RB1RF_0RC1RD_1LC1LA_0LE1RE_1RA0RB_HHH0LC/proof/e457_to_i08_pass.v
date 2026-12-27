(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 d0_to_e12_ret e105_to_e107_skel e105_to_e707_train e111_to_e612_bound e115_to_e362_gate e138_to_e758_atom
 e17_to_f74_low e184_to_e227_upper e19_to_e21_chk e200_to_i39_walk e202_to_i05_turn e20_to_ex5_tie e227_to_e335_child e26_to_e485_digits
 e331_pack_to_pack e33_to_e115_p10 e36_to_e78_old e450_to_xi2_site e456_branch_to_branch e477_to_f03_head e499_to_e512_hit e51_to_e111_item
 e51_to_e93_frz e687_to_x04_spent e708_to_x04_series e72_to_e74_stk e72_to_e76_stop e741_to_v11_wordall e74_to_e196_spill e758_to_i03_fold
 e77_to_perf_ta e79_to_e455_front e82_to_e456_cap e83_to_e89_tokj e84_to_zq_form e87_to_e608_exact e89_to_e701_range e93_to_e612_life
 f11_to_f80_f12_child f15_to_w59_price h94_to_x28_fser.
From L3 Require lin3i05_series.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e457_read.
Import lin3b2_rle lin3e9_inv lin3e20_zone lin3e26_step lin3e35_kap lin3e92_inv lin3e94_reg lin3e108_l1s lin3e331_pack lin3e331_read lin3e111_item
 lin3e123_chk lin3e123_tg lin3e130_cy lin3e107_cfold lin3e452_place.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma read_full ka i t G R : 3<=ka -> expOK i (t+1) ->
 remaining_side ka i t G R=trailR (GsT ka i t G) (den R 0inf).
Proof.
 intros K E. unfold remaining_side,GsT,rzT.
 rewrite trailR_app,map_map. cbn [trailR]. f_equal. apply map_ext_in. intros j J. apply in_seq in J.
 cbv beta. unfold fB. pose proof (tok_div3 ka K i j ltac:(lia)
   ltac:(unfold expOK in *;lia)). unfold PK in *. lia.
Qed.
End lin3e457_read.

Module lin3i03_front.
Import lin3e221_loop lin3r_rules lin3k_phi lin3b2_rle lin3e37_lean lin3e137_cnt lin3e221_blocks lin3e83_law lin3e35_kap lin3f01_enter lin3e331_unit
 lin3e707_train lin3f10_guard lin3f12_gap lin3e216_room lin3f13_dead lin3e93_sweep lin3f14_child lin3e709_walk lin3e707_token lin3e707_cost
 lin3e227_relay lin3e223_place lin3e20_zone lin3h05_origin lin3h96_series lin3h94_tail lin3h94_fold lin3h96_walk lin3i03_meter lin3i03_walk
 lin3i03_lead.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Theorem pass_trailS o n Fb Q w Rr :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S k in let a:=trailIndexO ka o h in let u:=turnsLeftO o m h in
 let g:=N.of_nat (6*Lp (PK ka)) in let b:=Nat.even u in
 Nat.even m=true -> leftCountO o m=1 ->
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o ->
 enables ka j d -> ~enables ka (j+2) (S d) -> (4*2^pK ka<=3840*Yq ka j (2+S d))%Z ->
 4<=u -> (2*p4 (upperP ka)<=Z.of_nat w<=64*p4 (upperP ka))%Z ->
 forall d0,frontP m Fb d0 ->
 exists obj len e q,StepM d0 obj len e /\
  q+(if b then 1 else 0)=2*PK ka+7+u*(PK ka+3)+S d /\
  deadR 9 (p4 (upperP ka)) b q (lin3e105_skel.rN (N.of_nat w)) e /\
  den (rearRunsO o n h a (S d) g (trainRuns (PK ka) w Rr)) 0inf=obj (den Rr 0inf).
Proof.
 intros ka m k j d h a u g b Ev Lc L Count En Bad Full U4 (Wlo & Whi) d0 [P D0].
 change (S m+2) with ka in D0.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Hg:g=L6K ka) by (unfold g;apply six_gap).
 assert (Pay:(L6K ka<=g)%N) by (rewrite Hg;lia).
 destruct (series_gen o n Q g L Count En Bad Full Pay) as (Ser & U1 & Sm).
 fold ka m k j d h a u in Ser,Sm.
 pose proof (count_smallO o n) as Cs. fold m ka in Cs.
 assert (Ts:tailSeedO o m=2) by (unfold tailSeedO;rewrite Ev,Lc;reflexivity).
 rewrite Ts in Ser.
 destruct (large_scale ka K) as (Big & B1 & B2).
 assert (R8:rOK 8) by (unfold rOK;lia).
 assert (R9:rOK (8+1)) by (unfold rOK;(clear;lia)).
 assert (Ub:u<=P0K ka) by lia. assert (Tb:S d<=P0K ka) by (clear - Big Cs Sm U4 d ka m u;lia).
 assert (C:PK ka+7+u*(PK ka+3)+S d+2<=lin3e707_train.ceiling ka+(2+1)).
 { unfold PK,lin3e707_train.ceiling. rewrite Nat.pow_2_r.
   pose proof (Nat.mul_le_mono_r _ _ (2*P0K ka+2+3) Ub). clear - Big Count Cs H Sm Ts U4 d ka m u;nia. }
 pose proof (snug_r _ _ _ _ _ _ D0) as D1.
 destruct (series_walkR 8 ka g (S d) _ u _ R8 K Ser false (PK ka+7) d0
   ltac:(unfold PK;lia) C D1) as (d1 & w1 & xs & obj & len & Step & Lv & W0 & Bx & _ & I & Eq).
 change (lastSide false u) with b in Lv,I.
 assert (PKb:422<=PK ka) by (unfold PK;(clear - Big Hg g ka;lia)).
 assert (Mu:4*(PK ka+3)<=u*(PK ka+3)) by (apply Nat.mul_le_mono_r;exact U4).
 rewrite Hg in *.
 destruct (gap_trainR 8 ka b w1 xs (L6K ka) d1 R8 K ltac:((clear - PKb U4 W0 ka u; lia)) ltac:(destruct b;(clear - C Hg I d g ka u; lia)) Bx
   (proj1 (last_gap ka K)) Lv) as (d2 & V & Af).
 set (q2:=w1+length xs+(if b then 0 else 1)) in *.
 set (c:=resM b xs (L6K ka)) in *.
 assert (Cc:c=2 \/ c=4).
 { unfold c,resM. rewrite (proj2 (last_gap ka K)). destruct b;[destruct xs|];auto. }
 assert (Q2:q2+3=PK ka+7+u*(PK ka+3)+S d) by (unfold q2;destruct b;(clear - Hg I d g ka u;lia)).
 assert (C2:q2+PK ka+1<=lin3e707_train.ceiling ka).
 { unfold PK,lin3e707_train.ceiling in *. rewrite Nat.pow_2_r in *.
   pose proof (Nat.mul_le_mono_r _ _ (2*P0K ka+2+3) Ub). (clear - C Cc Cs H Mu PKb Q2 Sm U4 Ub b c d h ka m q2 u; nia). }
 pose proof (small_cost (P0K ka) (q2+PK ka) ltac:(clear - Big ka;lia) ltac:(unfold lin3e707_train.ceiling in C2;(clear - C2 ka q2;lia))) as Sc.
 assert (Up:(p4 (PK ka)<=p4 (upperP ka))%Z).
 { apply compare_p4. unfold upperP,Pnx. clear - PKb U4 ka u;lia. }
 assert (Y64:(64<=p4 (upperP ka))%Z) by (clear - B1 B2 Hg Up g ka;lia).
 destruct (dead_liftR 8 ka b q2 c (N.of_nat w) (p4 (upperP ka)) d2 R8 R9 K ltac:(clear - PKb U4 W0 b ka q2 u;lia) C2 Cc Y64
   (lift_ok 8 (upperP ka) (q2+PK ka) R8 ltac:(unfold upperP,Pnx;(clear - Mu PKb U4 W0 b ka q2 u;lia)))
   ltac:(rewrite nat_N_Z;(clear - B2 Sc Up Whi Wlo Y64 ka q2;lia)) Af) as (e & E & Me).
 pose proof (StepM_trans _ _ _ _ _ _ _ Step
   (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V) (wordM_law _ _ _ _ E))) as Run.
 do 2 eexists. exists e,(q2+PK ka+(if b then 2 else 3)).
 split;[exact Run|]. split;[destruct b;(clear - Hg Q2 d g ka q2 u;lia)|]. split;[exact Me|].
 symmetry. cbv beta. rewrite <-(dead_render ka w Rr),<-markers,<-(Eq (trainRuns (PK ka) w Rr)). reflexivity.
Qed.
Definition passedM (M:Z) m (b:bool) (q c:nat) (Rr:list run) (dst:Q*tape) : Prop :=
 metAt M m (fun e=>deadR 9 (p4 (upperP (S m+2))) b q c e) (den Rr) dst.
Theorem met_pass_trail M o n Fb Q w Rr src :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S k in let a:=trailIndexO ka o h in let u:=turnsLeftO o m h in
 let g:=N.of_nat (6*Lp (PK ka)) in let b:=Nat.even u in
 Nat.even m=true -> leftCountO o m=1 ->
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o ->
 enables ka j d -> ~enables ka (j+2) (S d) -> (4*2^pK ka<=3840*Yq ka j (2+S d))%Z ->
 4<=u -> (2*p4 (upperP ka)<=Z.of_nat w<=64*p4 (upperP ka))%Z ->
 frontM M m Fb (rearRunsO o n h a (S d) g (trainRuns (PK ka) w Rr)) src ->
 exists dst q,src -[tm]->* dst /\
  q+(if b then 1 else 0)=2*PK ka+7+u*(PK ka+3)+S d /\
  passedM M m b q (lin3e105_skel.rN (N.of_nat w)) Rr dst.
Proof.
 intros ka m k j d h a u g b Ev Lc L Count En Bad Full U4 Wb Fr.
 set (Qe:=fun e:sst=>exists q,q+(if b then 1 else 0)=2*PK ka+7+u*(PK ka+3)+S d /\
     deadR 9 (p4 (upperP ka)) b q (lin3e105_skel.rN (N.of_nat w)) e).
 assert (St:forall s,frontP m Fb s -> exists ob len e,StepM s ob len e /\ Qe e /\
   den (rearRunsO o n h a (S d) g (trainRuns (PK ka) w Rr)) 0inf=ob (den Rr 0inf)).
 { intros s F0.
   destruct (pass_trailS o n Fb Q w Rr Ev Lc L Count En Bad Full U4 Wb s F0) as (obj & len & e & q & St & Eq & De & Dn).
   exists obj,len,e. split;[exact St|]. split;[exists q;exact (conj Eq De)|exact Dn]. }
 destruct (met_step M m (frontP m Fb) Qe _ (den Rr) src St Fr)
   as (dst & Run & (e & W & G & t & (q & Eq & De) & Rp & Ec & Mt)).
 exists dst,q. split;[exact Run|]. split;[exact Eq|].
 exists e,W,G,t. exact (conj De (conj Rp (conj Ec Mt))).
Qed.
End lin3i03_front.

Module lin3i05_res.
Import lin3e16_child lin3e35_kap lin3e72_ind lin3e35_hcr lin3e36_res lin3e36_resK lin3e21_res lin3e95_end lin3e98_real lin3e72_join lin3e96_ind
 lin3e137_end lin3e16_turn lin3e140_gap lin3e93_sweep lin3e456_mod lin3e196_train lin3e456_fit lin3e456_branch.
Local Open Scope Z_scope.
Lemma charge_gen P c k x :
 (exists j,c=8*j+3*k) -> (exists j,x=8*j+3*k) ->
 exists v,L30 P c (3*k-12*Z.of_nat (S P)-28) k x=120*v+30.
Proof.
 intros (u & ->) (v & ->). unfold L30,PO30,CD15.
 destruct (scale_res P) as ((a & A) & (b & B) & (d & D)).
 rewrite D. set (F:=FF P) in *.
 replace (Z.of_nat (S P)) with (Z.of_nat P+1) by lia. set (p:=Z.of_nat P).
 set (U:=87*(8*v+3*k)+6*(8*u+3*k)-2*k+(3*k-12*(p+1)-28)-4).
 replace (30*F*U) with (120*(a*U)) by (rewrite A;ring).
 replace (20*F) with (80+120*b) by (rewrite B;ring).
 exists (20+22*k+57*v+3*u+4*p+44*d+b-2*(p+3)*(F+1)-a*U). ring.
Qed.
Lemma last_res_gen m :
 let ka := (S m+2)%nat in
 let P:=P0K ka in let k:=kcK ka in
 exists v,L30 P (c1Z P (dK ka) k) (kpZ P k) k
   (Z.of_nat (rk P (dK ka) (G0K ka) (nnL m-1)))=120*v+30.
Proof.
 intros ka P k.
 pose proof (memo_seq_closed m) as (_ & N & L & _).
 destruct (fitsL m) as [[_ HF] H4]. fold ka in HF.
 assert (K:(3<=ka)%nat) by (unfold ka;lia).
 assert (Ft:fitsK ka (nnL m-1)) by (split;lia).
 destruct (last_chunk_nums ka _ K Ft) as [H _].
 cbv zeta in H. fold P k in H.
 destruct (GK_mod4 (S m) (seqL m) (i0K ka+(nnL m-1)) ltac:(lia) N L) as [z Z0].
 fold ka in Z0. rewrite Z0 in H.
 pose proof (lin3e35_hcr.lK_Z ka ltac:(lia)) as EL.
 assert (EP:Z.of_nat P=23*Z.of_N (lK ka)+4) by (unfold P,P0K;lia).
 assert (E16:exists X,4^Z.of_nat ka=16*X).
 { exists (4^Z.of_nat (ka-2)). replace (Z.of_nat ka) with (2+Z.of_nat (ka-2)) at 1 by lia.
   rewrite Z.pow_add_r by lia. reflexivity. }
 destruct E16 as (X & E16). rewrite E16 in EL.
 set (l:=Z.of_N (lK ka)) in *.
 assert (El:exists a,l=8*a+5) by (exists ((l-5)/8);lia).
 destruct El as (a & El).
 unfold kpZ. apply charge_gen.
 - unfold P. rewrite (lin3e35_hcr.c1Z_K ka K). fold P l.
   unfold PbK. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. fold P.
   exists (5*2^Z.of_nat P+(1010*l+326-10*Z.of_nat P-10)/8-k). lia.
 - set (x:=Z.of_nat (rk P (dK ka) (G0K ka) (nnL m-1))) in *.
   exists ((x-3*k)/8). lia.
Qed.
Theorem residue_one m b : residue m b=1%nat.
Proof.
 destruct (last_res_gen m) as (v & E).
 destruct (need_res m b) as (y & Y).
 unfold residue,bres,sweptI,gd2L. cbv zeta in E |- *. rewrite E,Y.
 replace ((120*v+30)/30) with (4*v+1) by lia.
 match goal with |- context[64*?tt+152-_] => set (t:=tt) end. replace ((-(64*t+152-(4*v+1-4*y))) mod 4) with 1 by lia.
 reflexivity.
Qed.
End lin3i05_res.

Module lin3i08_pass.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e712_rest lin3e37_lean lin3e137_cnt lin3e223_token lin3e223_cycle lin3e221_blocks lin3e368_origin
 lin3e36_res lin3e35_kap lin3e96_ind lin3f01_enter lin3e478_moves lin3e331_unit lin3e107_cfold lin3e707_train lin3f12_gap lin3e216_room lin3f13_dead
 lin3e93_sweep lin3f14_child lin3e709_walk lin3e707_token lin3e707_cost lin3e227_relay lin3e223_place lin3e20_zone lin3h96_walk lin3h96_series
 lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3f01_site lin3f01_guard lin3e787_stop
 lin3e700_space lin3f10_guard lin3h96_gap lin3i05_pinch lin3i05_unit lin3i05_series lin3i05_res lin3e758_meter lin3e758_cash lin3i03_meter
 lin3i03_front.
Local Opaque trailIndex headFits lin3e699_pin.measured.
Definition startMeter m b : Z :=
 (budget m b+Z.of_nat (olen1 (dead m b))+delta (sweptC m b)-8192*cash (sweptC m b))%Z.
Theorem met_pair_pass n q rear Fb h a t g R src :
 let m:=S n in let k:=level n in let u:=turnsLeft m h in
 let b:=negb (Nat.even u) in
 Nat.even m=false -> leftCount m=2 ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 chooseStop k q=CrossTwo -> tailArith k q CrossTwo ->
 gates k (20+8*q+8) (S (S (3+2*q))) ->
 enables k (nextEight (20+8*q+8)) (twoExtra (S (S (3+2*q)))) ->
 4<=u ->
 tailData n q rear CrossTwo h a t g R ->
 tailAt n (Lres m Fb) h a t g R src ->
 exists dst qq,src -[tm]->+ dst /\
  qq+(if b then 1 else 0)=sweep_size m+2*PK k+6+u*(PK k+3)+t /\
  64<=qq<=lin3e707_train.ceiling k /\
  passedM (startMeter m Fb) m b qq 3 (trailRuns (previousGaps k q) rear) dst.
Proof.
 intros m k u b Ev Two Room Room2 Stop Ar Gt En U4 TD Start.
 pose proof (residue_one m Fb) as Res.
 assert (K:3<=k) by (unfold k,level;lia).
 assert (O:Nat.odd m=true) by (unfold Nat.odd;rewrite Ev;reflexivity).
 pose proof TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & HR).
 destruct (crossing_gap k _ _ s mm K Gt En CD) as ((Wlo & Whi) & Wr).
 assert (Ej:firstIndex false (18+4*q)=nextEight (20+8*q+8)) by (unfold firstIndex,origin,nextEight;lia).
 assert (Ed:3+2*(q+2)=twoExtra (S (S (3+2*q)))) by (unfold twoExtra;lia).
 rewrite Ej,Ed in HR.
 set (w:=lowerGap k (nextEight (20+8*q+8)) (twoExtra (S (S (3+2*q)))) (bigToken s mm)) in *.
 set (Rr:=trailRuns (previousGaps k q) rear) in *.
 assert (Hg':g=L6K k) by (rewrite Hg;apply six_gap).
 assert (Pay:(L6K k<=g)%N) by (rewrite Hg';lia).
 destruct (two_series n q rear h a t g R Room Room2 Stop Ar TD Pay) as (Ser & T1 & Sm & U1).
 fold m k u in Ser,Sm,U1.
 unfold tailSeed in Ser. rewrite Ev,Two in Ser. change (2*2-1+1) with 4 in Ser.
 destruct (turn_facts n q Room) as (_ & _ & _ & I0 & _). fold k in I0.
 destruct (index_facts k (18+4*q) 1 I0) as (_ & A4 & Xa & _ & _).
 replace (18+4*q+1) with h in A4,Xa by (clear - Hg Hg' Hh k;lia). rewrite <-Ea in A4,Xa.
 assert (N:2*h+4<=cntA m false) by (clear - Hh Room2 m; lia).
 destruct (pair_pinch n Fb h a t g R src Ev Two A4 Xa N Start)
   as (mid & gz & P0 & Gz & W0 & G0 & n0 & Rp0 & Span & Run0).
 fold m k in Gz,Run0.
 destruct (pair_index n h a A4 Xa N Two) as (_ & _ & Li). fold m k in Li.
 rewrite Li in Gz.
 pose proof (gap_broad m gz Ev) as Gb. cbv zeta in Gb.
 replace (m+3) with k in Gb by (unfold m,k,level;lia). specialize (Gb Gz).
 destruct (pair_cap m Ev Two) as (X5 & T5). change (S m+2) with k in X5,T5.
 set (i:=i0K k+(nnL m-3)) in *.
 assert (R5:rOK 5) by (unfold rOK;(clear;lia)).
 assert (R8:rOK 8) by (unfold rOK;lia).
 assert (R9:rOK (8+1)) by (unfold rOK;(clear;lia)).
 pose proof (snugR_mono 5 8 k KV 1 _ 1 _ ltac:((clear; lia)) (swept_start m Fb O Res)) as D0.
 pose proof (pinch_size m) as Sz. change (S m+2) with k in Sz.
 set (q0:=sweep_size m) in *.
 destruct (large_scale k K) as (Big & B1 & B2).
 pose proof (count_smallO false n) as Cs. fold m k in Cs.
 assert (Ub:u<=P0K k) by lia. assert (Tb:t<=P0K k) by (clear - Big Cs Ht Room2 k m; lia).
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)).
 { unfold PK. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). lia. }
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. (clear - k; lia). }
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;(clear - Big k; lia)).
 assert (Mv:P0K k*(2*P0K k+5)=2*(P0K k*P0K k)+5*P0K k) by lia.
 destruct (first_unit 8 k q0 (sweptC m Fb) (N.of_nat gz) R8 K ltac:((clear - Big Sz k q0; lia)) ltac:((clear - Big Cl PKe Sz k q0; lia)) D0 Gb) as (d1 & E1 & F1).
 destruct (marks_read 8 k i (q0+PK k+2) _ d1 R8 K X5 T5 ltac:((clear - Big PKe Sz k q0; lia)) ltac:((clear - Big Cl PKe Sz k q0; lia)) F1) as (d2 & V2 & F2).
 destruct (lin3i03_walk.series_walkR 8 k g t 4 u _ R8 K Ser true (q0+PK k+2+5) d2 ltac:((clear - Big PKe Sz k q0; lia)) ltac:((clear - Big Cl Cs Ht Mu PKe Room2 Sz k m q0 u; lia)) F2)
   as (d3 & w1 & xs & obj & len & Step & Lv & Wl & Bx & _ & I & Eq).
 change (lastSide true u) with b in Lv,I.
 clear Hg. subst g.
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 destruct (gap_trainR 8 k b w1 xs (L6K k) d3 R8 K ltac:((clear - Big PKe Sz U4 Wl k m q0 u; lia)) ltac:(destruct b;(first [clear - Big Cl Cs Ht I Mu PKe Room2 Sz Wl k m q0 u; lia | clear - Big Cl Cs Ht I Mu PKe Room2 Sz k m q0 u; lia | lia])) Bx
   (proj1 (last_gap k K)) Lv) as (d4 & V4 & Af).
 set (q2:=w1+length xs+(if b then 0 else 1)) in *.
 set (c:=resM b xs (L6K k)) in *.
 assert (Cc:c=2 \/ c=4).
 { unfold c,resM. rewrite (proj2 (last_gap k K)). destruct b;[destruct xs|];auto. }
 assert (Q2:q2+4=q0+PK k+2+5+u*(PK k+3)+t) by (unfold q2;destruct b;(clear - I k q0 u; lia)).
 assert (C2:q2+PK k+1<=lin3e707_train.ceiling k) by (clear - Big Cl Cs Ht Mu PKe Q2 Room2 Sz k m q0 q2 u; lia).
 pose proof (small_cost (P0K k) (q2+PK k) ltac:((clear - Big k; lia)) ltac:(unfold lin3e707_train.ceiling in C2;(clear - C2 k q2; lia))) as Sc.
 assert (Up:(p4 (PK k)<=p4 (upperP k))%Z).
 { apply compare_p4. unfold upperP,Pnx. (clear - Big PKe k; lia). }
 assert (Y64:(64<=p4 (upperP k))%Z) by (clear - B1 B2 Up k; lia).
 destruct (dead_liftR 8 k b q2 c (N.of_nat w) (p4 (upperP k)) d4 R8 R9 K ltac:((clear - Big PKe Sz U4 Wl b k m q0 q2 u; lia)) C2 Cc Y64
   (lift_ok 8 (upperP k) (q2+PK k) R8 ltac:(unfold upperP,Pnx;(clear - Big Mu4 PKe Sz U4 Wl b k m q0 q2 u; lia)))
   ltac:(rewrite nat_N_Z;(clear - B2 Sc Up Whi Wlo Y64 k q2 w; lia)) Af) as (e & E5 & Me).
 rewrite Wr in Me.
 pose proof (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ E1:StepM _ (lin3e51_sweepv.objsV [lastA k gz]) _ _)
   (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V2)
   (StepM_trans _ _ _ _ _ _ _ Step
   (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V4) (wordM_law _ _ _ _ E5))))) as [Run Cost].
 destruct (Run _ _ Rp0 (Lpin m) n0 (den Rr 0inf)) as (W' & G' & t' & Rp' & X & EqM).
 cbv beta in X.
 rewrite <-(dead_render k w Rr),<-!markers,<-(Eq (trainRuns (PK k) w Rr)) in X.
 rewrite <-(read_full k i 4 (L6K k) _ K X5),<-as_A in X.
 assert (J:plan k (tailOffset m) (turnsLeft m h-1)<>[]).
 { intro C. apply (f_equal (@length _)) in C. rewrite plan_length in C. discriminate. }
 rewrite (reset_G k _ _ J),HR in Run0.
 exists (cfgS e W' (Lpin m) t' ([S0]^^(N.to_nat G') *> den Rr 0inf)),(q2+PK k+(if b then 2 else 3)).
 split;[exact (progress_trans _ _ _ _ P0 (progress_evstep_trans _ _ _ _ Run0 X))|].
 split;[destruct b;(clear - Q2 k q0 q2 u; lia)|]. split;[destruct b;(first [clear - Big Cl Cs Ht Mu PKe Q2 Room2 Sz U4 Ub Wl k m q0 q2 u; lia | clear - Big Cl Cs Ht Mu PKe Q2 Room2 Sz U4 Wl k m q0 q2 u; lia | lia])|].
 exists e,W',G',t'. split;[exact Me|]. split;[exact Rp'|]. split;[reflexivity|].
 refine (meter_move _ _ _ _ _ _ _ _ _ _ _ (Cost (ex_intro _ W0 (ex_intro _ G0 Rp0))) EqM).
 unfold meter,lin3e757_bound.span,startMeter,m. rewrite Span. (clear; lia).
Qed.
End lin3i08_pass.
