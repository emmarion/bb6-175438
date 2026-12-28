(* 3 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import b2_to_s3_walk c5_to_f84_kind d0_to_e18_cycle e0_to_e0_fastphi e111_conv_to_int e122_to_i44_rear e131_to_f79_base e134_to_i06_rear
 e15_to_e17_bval e209_to_zq_tail e221_to_e308_gate e235_to_x75_room e237_to_xx0_contact e242_to_f44_endv e270_to_e615_leaf e306_to_e534_residue
 e318_to_i23_rows e331_to_e709_stage e38_to_e239_charge e39_to_w48_pow e445_to_i49_final e478_to_e478_gen e556_to_i44_tape e573_to_e601_four e623_to_w03_size
 e724_to_xv5_poly e84_to_e734_frozen e93_to_e191_boundary f10_to_f10_stage.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3f80_f74_low.
Import List lin3b2_rle lin3e227_upper lin3e525_tick lin3e0_fastphi lin3e331_unit lin3f10_guard lin3e714_reserve lin3e93_sweep lin3e20_zone lin3f30_ten
 lin3f40_pay lin3e572_start lin3e299_loose lin3f27_link lin3f31_ten.
Local Opaque lin3e93_sweep.p4 tollL.
Section J4_b0.
Import Arith List ZArith NArith Lia Individual62 ES_v3 lin3e17_val lin3e39_sz lin3e105_skel lin3e714_train lin3e718_object lin3e723_train lin3e723_intro
 lin3e737_ramp lin3f23_read lin3e93_sweep.
Local Opaque p4.
Theorem pair_half mg P h y g q s : h<=1 ->
 rOK mg -> rOK (mg+1) -> 128<=P -> smallFee P y -> priceB P g -> ChSz P -> residueB P g=3 ->
 Z.to_nat (mg-536870912)+(P+40)<=q -> q+3*P+12<=limit P ->
 margin mg (p4 P) KE h q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  margin (mg+2) (p4 (Pnx P)) K1 (1-h) (q+3*P+7+h) 3 e /\
  forall T,den (trailRuns [sixGap P] (runsA P (Some y) (runsB P (Some g) T))) 0inf=obj (den T 0inf).
Proof.
 intros Hh R0 R1 L (Bound & Yr) Pb Ch Rb Q Lim H.
 destruct (lin3f31_pair.bottom_unit1 mg P FE h y q s Hh R0 L ltac:(discriminate)
    (lin3f31_pair.fee_small P y L Bound Yr) Q ltac:(lia) H) as (b & O & F).
 pose proof (limit_mono P (2*P+1) ltac:(lia)) as L2.
 assert (WE:wideEnough P (q+P+4)) by (unfold wideEnough;lia).
 destruct (lin3e734_frozen.word_V (mg+1) (mg+2)%Z P (halfP P) h (q+P+4) b g
   Hh (proj1 R1) ltac:(unfold rOK in R1;lia) Ch WE ltac:(lia) Pb ltac:(unfold halfP;lia) F)
   as (e & X & K).
 { intros u V. replace (mg+2)%Z with (mg+1+1)%Z by lia.
   exact (lift_any (mg+1) (p4 (halfP P)) (Pnx P) KE (1-h) (q+P+4+h-1+(2*P+2)) 2 u R1
     (lin3f27_link.p4_nonneg _) ltac:(unfold Pnx;lia) V). }
 rewrite Rb in K.
 do 2 eexists. exists e.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _
   (lin3f79_base.full_motionL _ _ _ _ O) (lin3f79_base.vobjXC_okL _ _ _ X))|].
 split;[replace (q+3*P+7+h) with (q+P+4+h-1+(2*P+2)+2) by lia;exact K|].
 intro T. rewrite (view_unit [sixGap P] P y _ ltac:(lia)),lin3h97_link.frozen_view. reflexivity.
Qed.
End J4_b0.
(* Every contact has five saved gaps, a pair and a loose last word.
   The pair leaves K1 for all three entries. Only its width varies.
   a is the head on KE, so the head on K1 is 1-a. *)
Import lin3e107_cfold lin3e626_kind lin3e714_train lin3e105_skel.
Definition pairGain a fr := match fr with FE=>7+a | F1=>9 | FV=>6+a end.
Theorem ten_link2 mg D w lo hi yhi fr a b q s :
 let C:=Pnx D in let h:=q+5+3*D+pairGain a fr+C+(4-a) in
 a<=1 -> (fr<>FV \/ b=3) -> tenGuard1 mg D w lo hi yhi fr -> lo<=q<=hi ->
 margin mg (p4 D) (fK fr) (headDigit fr a) q b s ->
 exists obj len e bd,lin3f79_base.StepOKL s obj len e /\ rOK (mg+3) /\
  margin (mg+3) (p4 (PEof C)) KE a h bd e /\ 66<=h<=yhi /\
  forall T,den (runsZ D w T) 0inf=obj (den T 0inf).
Proof.
 intros C h A B ((u & gs & y & x & -> & Len & Tg & Fee & Pb & Reg & Rb & Band)
   & R0 & R3 & L & Lo & Rm & Hi1 & Hi2 & Yh) Q H.
 fold C in Band,Hi2,Yh. set (g:=Z.to_N (u-tollL C)) in *.
 destruct (gaps_from mg D a fr b gs q s (proj1 R0) L Tg ltac:(lia) ltac:(lia)
   ltac:(rewrite Len;intuition discriminate) H) as (e1 & E1 & M1).
 pose proof (lin3f79_base.vtrainC_okL _ _ _ E1) as Run1. rewrite Len in M1.
 assert (R2:rOK (mg+2)) by (unfold rOK in *;lia).
 assert (Pair:exists o2 l2 e2,lin3f79_base.StepOKL e1 o2 l2 e2 /\
   margin (mg+2) (p4 C) K1 (1-a) (q+5+3*D+pairGain a fr) 3 e2 /\
   forall T,den (trailRuns [sixGap D] (runsA D (Some y) (runsB D (Some x) T))) 0inf=o2 (den T 0inf)).
 { pose proof (pair_half mg D a y x) as Half.
   destruct fr;cbn [fK headDigit afterGaps gapAdj pairGain] in *.
   - rewrite Nat.sub_0_r in M1.
     replace (q+5+3*D+(7+a)) with (q+5+3*D+7+a) by lia.
     exact (Half (q+5) e1 A R0 ltac:(unfold rOK in *;lia) L Fee Pb
       (proj1 (proj2 Reg)) Rb ltac:(lia) ltac:(lia) M1).
   - destruct Fee as (Fy & Ry). rewrite Nat.sub_0_r in M1.
     exact (lin3f80_f31_pair.bottom_pair1 mg D a y x (q+5) e1 A R0 R2 L
       (lin3f31_pair.fee_small D y L Fy Ry)
       (lin3f55_class.word_from_price D x Reg L Pb Rb) ltac:(lia) ltac:(lia) M1).
   - replace (q+5+3*D+(6+a)) with (q+5-1+3*D+7+a) by lia.
     exact (Half (q+5-1) e1 A R0 ltac:(unfold rOK in *;lia) L Fee Pb
       (proj1 (proj2 Reg)) Rb ltac:(lia) ltac:(lia) M1). }
 destruct Pair as (o2 & l2 & e2 & Run2 & M2 & D2).
 assert (G:6<=pairGain a fr<=9) by (destruct fr;cbn [pairGain];lia).
 destruct (lin3f80_f30_ten.loose_link (mg+2) C K1 (1-a) (q+5+3*D+pairGain a fr) e2 g R2
   ltac:(unfold C,Pnx;lia) ltac:(discriminate) Band
   ltac:(unfold C,Pnx;destruct fr;cbn [pairGain] in *;lia) ltac:(lia) M2)
   as (o3 & l3 & e3 & Run3 & M3 & D3).
 replace (mg+2+1)%Z with (mg+3)%Z in M3 by lia.
 do 2 eexists. exists e3,(rN g).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1
   (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Run3))|].
 split;[exact R3|]. split.
 - unfold h. destruct a as [|[|a]];[| |lia].
   + replace (q+5+3*D+pairGain 0 fr+C+(4-0)) with (3+(q+5+3*D+pairGain 0 fr+C+1)) by lia. exact M3.
   + replace (q+5+3*D+pairGain 1 fr+C+(4-1)) with (2+(q+5+3*D+pairGain 1 fr+C+1)) by lia. exact M3.
 - split;[unfold h;lia|].
   intro T. unfold singleton,loose. cbn [runsZ]. change (runsB (Pnx D) None T) with T.
   rewrite trailRuns_cat,trailRuns_den,markers,D2. fold C.
   change (6*lin3e0_fastphi.LpF C)%N with (sixGap C). fold g. rewrite D3. reflexivity.
Qed.
(* The child reaches a line with the same pair and suffix calculation
   whether or not it previously crossed any intermediate rows. *)
Theorem ten_end mg D w lo hi yhi fr q s kind N R s0 o1 l1 :
 let C:=Pnx D in let h:=q+5+3*D+pairGain 0 fr+C+4 in
 tenGuard1 mg D w lo hi yhi fr -> lo<=q<=hi -> frontAt mg D fr q s ->
 suffix kind N=den R 0inf -> lin3f44_endv.farOKd kind KE ->
 128<=N -> N+2<=PEof C -> yhi+N+5<=limit N -> lin3f79_base.StepOKL s0 o1 l1 s ->
 exists obj len st r X k' h' y b, StepOKC s0 obj len st /\
  obj 0inf=o1 (den (runsZ D w R) 0inf) /\ rOK r /\ (0<=X)%Z /\ margin r X k' h' y b st /\
  h+N+2<=y<=h+N+8 /\ lin3f83_kind.endKind kind 0 k' h' /\ (kind=DeathTrain -> y=h+N+5) /\
  (forall W G,Rep s0 W G -> (Z.of_nat len<=p4 (y+7)+6*p4 (PEof C))%Z).
Proof.
 intros C h TG Q M Tail OK N128 NP Lim Run1.
 destruct (ten_link2 mg D w lo hi yhi fr 0 3 q s (Nat.le_0_l _) (or_intror eq_refl) TG Q M)
   as (o2 & l2 & e2 & bd & Run2 & Rm & M2 & Yh & D2).
 cbn [Nat.sub] in M2,Yh. fold C h in M2,Yh.
 destruct (lin3f84_kind.far_end_d4 (mg+3) (PEof C) kind 0 h bd N e2 R Rm N128 NP ltac:(lia) ltac:(lia)
   (Nat.le_0_l 1) OK Tail M2)
   as (o3 & l3 & st & r' & X' & k' & h' & q' & b' & Run3 & E & Rr & Xp & M3 & Sz & EK & Exact & L3).
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2) as Run12.
 exists (fun z:side=>o1 (o2 (o3 z))),(l1+l2+l3),st,r',X'. exists k',h',q',b'.
 split;[exact (StepOKC_trans _ _ _ _ _ _ _ (lin3f79_base.StepOKL_weak _ _ _ _ Run12) Run3)|].
 split;[rewrite E,D2;reflexivity|]. split;[exact Rr|]. split;[exact Xp|]. split;[exact M3|].
 split;[lia|]. split;[exact EK|]. split;[exact Exact|].
 intros W G HR.
 pose proof (lin3f81_top.len_between _ _ _ W G _ _ _ _ _ _ HR (lin3f79_base.StepOKL_law _ _ _ _ W G Run12 HR) Rm (Z.lt_le_incl _ _ (lin3e111_conv.p4_pos _)) M2) as LB.
 pose proof (lin3f81_top.p4_mono (h+9) (q'+7) ltac:(clear -Sz;lia)) as PM.
 clear -LB PM L3. lia.
Qed.
End lin3f80_f74_low.

Module lin3zh1_entry.
(* Numbers of level 6: P0K at level 6 (pk6), and the sizes at its entry (sizes6). *)
Lemma pk6 : Z.of_nat (lin3e35_kap.P0K 6)=31399%Z. Proof. vm_compute. reflexivity. Qed.
Local Opaque lin3e35_kap.P0K.
Lemma sizes6 : Z.of_nat (lin3zh0_arrive.p6 6)=15983280%Z /\ Z.of_nat (lin3zh0_arrive.e6 6)=32060764%Z /\ Z.of_nat (lin3e476_step.jump_at 6)=1915482%Z.
Proof.
 pose proof pk6 as P. destruct (lin3zh0_arrive.prices6 6) as [A B]. pose proof (lin3zh0_arrive.size6 6) as C.
 pose proof (proj1 (lin3e596_reserve.reserve_prices 6)) as D. pose proof (lin3e514_deficit.exponent_distance 6) as E.
 assert (U:lin3e514_deficit.upstairs 6=32*lin3e35_kap.P0K 6+72) by (unfold lin3e514_deficit.upstairs,lin3e223_place.upperP,lin3e20_zone.Pnx,lin3e35_kap.PK;lia).
 unfold lin3e20_zone.PEof in E. lia.
Qed.
End lin3zh1_entry.

Module lin3zh8_top.
(* The common rear walk over the contact, and the size identities at level 6. *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e35_kap lin3e38_lvl lin3e584_row.
Local Opaque profile P0K.
Lemma pl4 k : PL k 4=512*P0K k+1192. Proof. cbn [PL]. unfold Pnx,PK. lia. Qed.
(* All fronts finish in the same state. The entry can shift the
   width by at most two, which the suffix estimate already allows. *)
Theorem rear_word (r:Z) M n T w (R:list run) q b fl (c:Q*tape) : let Cc:=Pnx T in
 (1<=r<Z.of_nat T)%Z -> lin3i13_top.holdAt T w -> (fl<>lin3f27_link.FV \/ b=3) -> 2*T<=q<=16*T ->
 lin3i44_tape.atGM M (S n) r T (fl,b) q (runsZ T w R) c ->
 exists dst bb q1,q<=q1+2 /\ q1<=q /\ c -[tm]->* dst /\
  lin3i03_meter.metAt M (S n) (fun s=>lin3e727_six.funding (r+3) false (PEof Cc) (q1+5+3*T+9+Cc+3) bb s) (den R) dst.
Proof.
 intros Cc Rr Hold B Q At.
 assert (L:128<=T).
 { destruct Hold as (u & gs & y & g & _ & _ & _ & _ & _ & Reg & _).
   pose proof (proj1 (proj1 Reg)). lia. }
 assert (Guard:lin3f31_ten.tenGuard1 r T w q q (q+5+3*T+Cc+13) fl).
 { split;[exact Hold|].
   pose proof (lin3v05_end.limit_lin T 2 ltac:(lia)).
   pose proof (lin3v05_end.limit_lin Cc 1 ltac:(unfold Cc,Pnx;lia)).
   unfold lin3f10_guard.rOK,Cc,Pnx in *. destruct fl;repeat split;lia. }
 set (gain:=lin3f80_f74_low.pairGain 1 fl).
 assert (G:7<=gain<=9) by (destruct fl;cbn [gain lin3f80_f74_low.pairGain];lia).
 set (q1:=q+gain-9).
 set (W:=q1+5+3*T+9+Cc+3).
 assert (St:forall s,lin3i42_link.stateG r T (fl,b) q s ->
   exists o len e,lin3f79_base.StepOKL s o len e /\
   (exists bb,lin3e727_six.funding (r+3) false (PEof Cc) W bb e) /\
   den (runsZ T w R) 0inf=o (den R 0inf)).
 { intros s H.
   destruct (lin3f80_f74_low.ten_link2 r T w q q _ fl 1 b q s (le_n _) B Guard
     (conj (le_n _) (le_n _)) H) as (o & len & e & bb & Run & _ & End & _ & E).
   exists o,len,e. split;[exact Run|]. split;[|exact (E R)].
   exists bb. replace W with (q+5+3*T+gain+Cc+(4-1)) by (unfold W,q1;lia). exact End. }
 destruct (lin3i03_meter.met_step M (S n) _ _ _ _ c St At) as (dst & Run & Rear).
 destruct Rear as (s & U & G' & t & (bb & End) & Z).
 exists dst,bb,q1. split;[unfold q1;lia|]. split;[unfold q1;lia|]. split;[exact Run|].
 exists s,U,G',t. exact (conj End Z).
Qed.
Lemma rear_hold (r:Z) M n k i w (R:list run) q fl (c:Q*tape) : let T:=dP (profile k i) in let Cc:=Pnx T in
 i+6<=k -> (1<=r<=12+Z.of_nat i)%Z -> lin3f47_edge.fullAt k i w -> 2*T+1<=q<=16*T ->
 lin3i44_tape.atGM M (S n) r T (fl,3) q (runsZ T w R) c ->
 exists dst bb q1,q<=q1+2 /\ q1<=q /\ c -[tm]->* dst /\
  lin3i03_meter.metAt M (S n) (fun s=>lin3e727_six.funding (r+3) false (PEof Cc) (q1+5+3*T+9+Cc+3) bb s) (den R) dst.
Proof.
 intros T Cc K Rr (s & p & v & St & Band & Ten & Ex & LP) Q At.
 assert (T5:i+128<=T).
 { unfold T. rewrite lin3e684_depth.price_at. clear. induction i as [|i IH].
   - change (4+0) with 4. rewrite pl4. lia.
   - rewrite (Nat.add_succ_r 4 i). change (S i+128<=Pnx (PL k (4+i))). unfold Pnx. lia. }
 destruct (lin3f59_rows.profile_basic k i 0 ltac:(lia) K) as (Rg & A & _).
 refine (rear_word r M n T w R q 3 fl c ltac:(lia) _ (or_intror eq_refl) ltac:(lia) At).
 eexists. exact (lin3i13_top.top_pin _ _ s p v w Rg A (lin3e288_class.max_width _ (proj1 (proj1 A))) St Band Ten Ex LP).
Qed.
End lin3zh8_top.
