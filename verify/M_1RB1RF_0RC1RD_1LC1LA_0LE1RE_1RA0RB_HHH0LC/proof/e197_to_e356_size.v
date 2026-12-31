(* 12 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import e107_to_e472_return b2_to_s3_walk d18_to_d26_hand e112_to_e216_room e12_to_e12_place e131_to_f79_base e136_to_e608_balance
 e137_to_e293_walk e17_to_e54_endl e210_to_e690_price e21_to_e196_balance e37_to_e127_toti e74_to_e96_ind e93_to_e191_boundary r_to_t_count
 e126_to_e402_gate d0_to_e18_cycle e35_to_e702_origin e83_to_e105_model e89_to_e493_accept e89_to_e701_range e9_to_e16_pi lin3e93_sweep
 e111_conv_to_int e134_to_i06_rear e478_to_e478_gen.
From L3 Require lin3e105_skel.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e226_train.
Local Open Scope nat_scope.
Definition trainExit q p := q+p+2.
End lin3e226_train.

Module lin3e359_end.
Import lin3e126_read lin3e209_supply.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition end_size p := (2*p+tsize p)%nat.
Definition next_size p := (2+end_size p)%nat.
End lin3e359_end.

Module lin3e360_gap.
Import lin3e35_kap.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition baseE ka := 2*P0K ka+3.
End lin3e360_gap.

Module lin3e360_open.
Import lin3e35_kap lin3e209_supply lin3e216_room lin3e360_gap lin3e359_end lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma funds_next ka :
 (64*p4 (baseE ka)<=p4 (S (next_size (P0K ka))))%Z.
Proof.
 pose proof (compare_p4 (S (S (S (baseE ka)))) (S (next_size (P0K ka)))
   ltac:(unfold baseE,next_size,end_size,tsize;lia)) as T.
 rewrite !(fourS (S _)),fourS in T. lia.
Qed.
End lin3e360_open.

Module lin3e205_arrival.
Import lin3k_phi lin3r_rules lin3t_round lin3b1_jump lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_any lin3e35_kap lin3e36_res lin3e35_size lin3e35_cst
 lin3e27_merge lin3e16_turn lin3e702_origin lin3e78_old lin3e82_word lin3e83_law lin3e92_inv lin3e93_sweep lin3e205_turn lin3c3_marker lin3e360_gap.
Local Open Scope Z_scope. Local Open Scope nat_scope.
(* The register that starts below a pair has a word: its value follows from the fee. *)
Definition arriveV ka i := (fee15 ka i/15-p4 (S (baseE ka))-6*pK ka-18)%Z.
Definition gap4 ka i u := Z.to_nat (Z.of_nat u-2-room_at ka i).
Theorem pair ka i u : 3<=ka -> fits ka (S i) -> let e:=(8*Z.of_nat (P0K ka)+20)%Z in (e<=arriveV ka i)%Z -> (e+room_at ka i<=Z.of_nat u)%Z ->
 exists X n c, length X=2*P0K ka+3 /\ c<=gap4 ka i u+4 /\ (Ew X+Z.of_nat c=arriveV ka i+4)%Z /\
 forall l r, input ka i u l r -[tm]->+ cfgR l n (regP [0] X) (tc t1 *> [S0]^^(gap4 ka i u+4-c) *> mk6 *> r).
Proof.
 intros K F e Pos U. destruct (pair_turn ka K i F) as (s & n & c & S1 & Cc & Fee & _ & Go).
 assert (Ce:(Z.of_N c+4<=e)%Z) by (unfold e,PK in *;clear - Cc;lia). clearbody e.
 assert (V:(arriveV ka i=Z.of_N (bOf (S (PK ka)) s)+Z.of_N c-4+Cw (S (PK ka)) true)%Z).
 { rewrite (Cw_K ka K). unfold arriveV. rewrite <-Fee,(Z.mul_comm 15),Z.div_mul by lia.
   replace (S (baseE ka)) with (S (S (PK ka))) by (unfold baseE,PK;lia).
   rewrite p4_eq,lin3e35_hcr.pow4_L,lin3s7_blk.LpN_S. unfold PK,pK. lia. }
 pose proof (origin_shift (PK ka)) as Shift. pose proof (Cw_K ka K) as CT. set (q:=S (PK ka)) in *.
 assert (Q:q=2*P0K ka+3) by (unfold q,PK;lia).
 assert (High:(LpN q<s)%N).
 { apply N.nle_gt. intro Low. destruct (N.eq_dec s 0) as [->|S0].
   - pose proof (bOf_psi q 0 ltac:(lia)) as B. pose proof (cQ_K ka K) as C. fold q in C. rewrite C in B.
     pose proof (lin3e93_sweep.four_pos (S (baseE ka))). lia.
   - assert (R:(s-1<LpN q)%N) by lia.
     pose proof (lin3e27_merge.entry_price q false _ (blk_okG q (s-1) R) (blkN_length _ _)) as E. rewrite (idx_blkN q _ R) in E.
     change (stOf q false (s-1)) with (s-1+1)%N in E. replace (s-1+1)%N with s in E by lia.
     pose proof (lin3c1_entry.Ew_ub (blkN q (s-1))) as W. rewrite blkN_length in W. lia. }
 assert (R:(s-LpN q-1<LpN q)%N) by lia.
 set (X:=blkN q (s-LpN q-1)).
 pose proof (lin3e27_merge.entry_price q true X (blk_okG _ _ R) (blkN_length _ _)) as E. unfold X in E at 1. rewrite (idx_blkN q _ R) in E.
 change (stOf q true (s-LpN q-1)) with (s-LpN q-1+(LpN q+1))%N in E. replace (s-LpN q-1+(LpN q+1))%N with s in E by lia.
 assert (W:regP [0%nat] X=lin3k_phi.enc (lin3k_phi.phiO q (N.to_nat s))).
 { unfold X. rewrite <-(N2Nat.id (s-LpN q-1)),blkN_eq,<-code_reg by (rewrite ?LpN_eq in *;lia). do 2 f_equal. unfold lin3k_phi.sof. cbn [Nat.eqb]. rewrite LpN_eq in *. lia. }
 exists X,(N.to_nat n),(N.to_nat c). split;[unfold X;rewrite blkN_length;exact Q|]. split;[unfold gap4;lia|]. split;[lia|]. intros l r.
 assert (U3:3<=u) by (unfold room_at in U;pose proof (PZ ka K);unfold pK in U;lia).
 apply bare_rear;[exact U3|]. rewrite W. pose proof (Go l (gap4 ka i u+4-N.to_nat c) (mk6 *> r)) as Run.
 replace (Z.to_nat (Z.of_nat (gap4 ka i u+4-N.to_nat c)+Z.of_N c-4+room_at ka i)) with (u-2) in Run by (unfold gap4;lia). exact Run.
Qed.
End lin3e205_arrival.

Module lin3e360_lower.
Import lin3e714_reserve lin3e105_skel lin3b1_jump lin3e35_kap lin3e36_res lin3e83_law lin3e196_short lin3e205_arrival lin3e136_gap lin3e89_arr
 lin3e360_gap lin3e93_sweep lin3e196_spill.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma base_square ka :
 let z:=p4 (P0K ka) in p4 (baseE ka)=64*z*z.
Proof.
 intro z. replace (baseE ka) with (3+(P0K ka+P0K ka))%nat by (unfold baseE;lia).
 rewrite !p4plus. change (p4 3) with 64. unfold z. ring.
Qed.
Lemma value_fee ka i : (3<=ka)%nat ->
 15*(arriveV ka i+p4 (S (baseE ka))+6*pK ka+18)=fee15 ka i.
Proof.
 intro K. pose proof (lin3e89_tokj.tok1_15 ka i K) as T. unfold tok15 in T.
 assert (F:fZ ka=4*(3*Z.of_N (LpN (P0K ka))+1)) by (unfold fZ,wZ; rewrite <-(WWZ ka K),lin3e35_hcr.pow4_L; reflexivity).
 pose proof (Z.div_mod (fee15 ka i) 15 ltac:(lia)). pose proof (Z.mod_pos_bound (fee15 ka i) 15 ltac:(lia)).
 unfold arriveV. lia.
Qed.
Lemma value_identity ka i : (3<=ka)%nat ->
 let z:=p4 (P0K ka) in
 15*(arriveV ka i+p4 (S (baseE ka)))=
   22*(16*z*(16*z))-480*z*atV ka i-172.
Proof.
 intros K z. pose proof (value_fee ka i K) as V.
 assert (F:fZ ka=16*z).
 { rewrite fZ_pow by exact K. replace (P0K ka+2)%nat with (S (S (P0K ka))) by lia.
   rewrite <-p4_eq,!fourS. unfold z. ring. }
 unfold fee15 in V. rewrite F in V. rewrite (pre_value ka i K). fold (price_at ka i).
 ring_simplify in V. ring_simplify. lia.
Qed.
Lemma room_le ka i : (3<=ka)%nat -> (i<=12*ka)%nat -> 0<=2+room_at ka i<=3*p4 (S (P0K ka)).
Proof.
 intros H J. pose proof (first_room ka i H J) as I.
 pose proof (p4_Lp (P0K ka)). unfold lin3e451_pairs.strength,room_at in *. rewrite LpN_eq. unfold pK in *. lia.
Qed.
(* The register behind a pair starts in the middle half of its range. *)
Lemma initial_value ka i : (3<=ka)%nat -> (i<=12*ka)%nat ->
 4*p4 (baseE ka)<=3*arriveV ka i<=6*p4 (baseE ka) /\ 2^25*p4 (P0K ka)<=p4 (baseE ka).
Proof.
 intros K J. set (z:=p4 (P0K ka)).
 assert (A:0<=atV ka i<=z).
 { pose proof (first_room ka i K J) as I. pose proof (first_room ka 1 K ltac:(lia)) as O.
   rewrite fourS in I,O. unfold lin3e451_pairs.strength in I,O. pose proof (GK_S ka K 0) as D.
   rewrite (pre_value ka i K). unfold dZK,pK,z in *. lia. }
 pose proof (value_identity ka i K) as V. pose proof (base_square ka) as Sq. cbv zeta in V,Sq. rewrite fourS in V. fold z in V,Sq.
 pose proof (lin3e216_room.compare_p4 10 (P0K ka) ltac:(pose proof (lin3e35_cst.P0_ge ka K);lia)) as Zp. change (p4 10) with 1048576 in Zp. fold z in Zp.
 pose proof (Z.mul_le_mono_nonneg_l 1048576 z z ltac:(lia) Zp). pose proof (Z.mul_le_mono_nonneg_l _ _ z ltac:(lia) (proj2 A)). pose proof (Z.mul_nonneg_nonneg z _ ltac:(lia) (proj1 A)).
 clear - V Sq Zp H H0 H1. lia.
Qed.
Lemma early_margin ka i u : (3<=ka)%nat -> (i<=2*ka)%nat -> p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)) ->
 let p:=P0K ka in let I:=arriveV ka i-Z.of_nat (gap4 ka i u) in
 let e:=8*Z.of_nat p+20 in e<=arriveV ka i /\ e+room_at ka i<=Z.of_nat u /\ margin 5 (p4 (2*p)) K1 1 (2*p+3) (bres I) (K1,[0%nat],(2*p+3)%nat,I).
Proof.
 intros K J [D U] p I e. pose proof (lin3e93_sweep.four_pos p) as Fp. assert (Ep:e<=p4 p) by (unfold e;pose proof (lin3e35_cst.P0_ge ka K) as P9;rewrite p4_eq;pose proof (lin3e38_lvk.p4_lin p ltac:(unfold p;lia));lia).
 pose proof (room_le ka i K ltac:(lia)) as Room. destruct (initial_value ka i K ltac:(lia)) as (V & Z). pose proof (four_pos p).
 unfold PbK in D. rewrite !fourS in D. rewrite fourS in U,Room. fold p in D,U,Room,Z.
 split;[lia|]. split;[lia|]. split;[repeat split;left;exact (conj (bres_lt I) eq_refl)|]. exists (p4 (baseE ka)).
 assert (B:p4 (baseE ka)=64*p4 (2*p)) by (unfold baseE;fold p;rewrite Nat.add_comm,p4plus;reflexivity).
 change (2*p+3)%nat with (baseE ka). unfold lin3e111_marg.zl,lin3e111_marg.Mg,lin3xs6_rel.dn,lin3xs6_rel.nu,lin3xs6_rel.keep. cbn [isV].
 unfold I,gap4. lia.
Qed.
End lin3e360_lower.

Module lin3e360_pair.
Import lin3e83_law lin3e203_ret lin3e205_arrival lin3e360_gap.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition leftE ka i v :=
 (Z.of_nat v-2-room_at ka i-exitCost (baseE ka) (arriveV ka i))%Z.
End lin3e360_pair.

Module lin3e371_end.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition endHeight q p := S (p+q).
End lin3e371_end.

Module lin3e359_cross.
Import lin3e714_reserve lin3e714_read lin3e714_step lin3e366_drop lin3e105_skel lin3e111_marg lin3e213_contact lin3e213_train lin3e214_end
 lin3e359_end lin3e126_read lin3d25_train lin3r_rules lin3k_phi lin3e35_kap lin3e36_res lin3e82_word lin3e107_cfold lin3c3_marker lin3e205_arrival
 lin3e360_lower lin3e197_dash lin3e209_supply lin3e205_turn lin3e356_width lin3e203_ret lin3e136_gap lin3r_round.
Local Open Scope Z_scope. Local Open Scope nat_scope.
(* Both openings read the same pair and go on with a register that has a margin and the head digit 0. *)
Lemma opening ka i u : 3<=ka -> i<=1 -> (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z ->
 let p:=P0K ka in exists b s,margin 5 (p4 (2*p)) K1 1 (2*p+3) b s /\ lower s /\ forall h l r,exists c,
 input ka (S (S i)) u l (openTrain Short (PbK ka) h r) -[tm]->+ c /\
 holding s (u+pair_width ka (S (S i))-3) l (train Short (S (S p)) h r) c.
Proof.
 intros H K U p. destruct (early_margin ka (S (S i)) u H ltac:(lia) U) as (Pos & Room & M).
 destruct (lin3e205_arrival.pair ka (S (S i)) u H (lin3e78_old.early_fits ka (S (S (S i))) H ltac:(lia)) Pos Room) as (X & n & c & L & Cg & E & Pair).
 pose proof (arrival_width _ _ _ _ _ _ Pair) as Width.
 do 2 eexists. split;[exact M|]. split;[reflexivity|]. intros h l r. eexists. split;[apply Pair|].
 exists X,(N.of_nat (gap4 ka (S (S i)) u+4-c)),n. split.
 { split;[intro R;subst X;cbn in L;lia|]. split;[exact L|]. split;[reflexivity|]. unfold Eh. cbn [hv]. lia. }
 rewrite Nat2N.id. split;[cbn [clS];lia|reflexivity].
Qed.
(* A regular level reads the pair, the train before it, the gap, one marker and the rear, and dies there. *)
Theorem regular_fall ka i h u f :
 3<=ka -> i<=1 -> (p4 (wide (P0K ka))<=Z.of_nat h<=3*p4 (S (wide (P0K ka))) /\ Z.of_nat h mod 4=1)%Z ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z ->
 let p:=P0K ka in let e:=next_size p in (power e<=Z.of_nat f)%Z -> forall l r,exists v b,
 (p4 (S e)<=Z.of_nat v<=3*p4 (S e))%Z /\ (Z.of_nat f-power e<=Z.of_nat b<=Z.of_nat f)%Z /\
 input ka (S (S i)) u l (openTrain Short (PbK ka) h (mk6 *> openTrain Long (wide p-1) f r)) -[tm]->+
 lin3t_round.CHr l [2;v] [Tp] (openTrain Short (e-1) b r).
Proof.
 intros H K (S1 & M1) U p e Pay l r. fold p in S1.
 destruct (opening ka i u H K U) as (b0 & s & M & L & Start). fold p in M,Start.
 destruct (Start h l (mk6 *> openTrain Long (wide p-1) f r)) as (c0 & Run & Hold). clear Start.
 replace (wide p-1) with (2*p) in Hold by (unfold wide;lia).
 assert (P:40<=p) by (unfold p;pose proof (PZ ka H);pose proof (lZ ka H);lia).
 pose proof (scale_square p ltac:(clear - P;lia)) as Sq. pose proof (scale_square (2*p) ltac:(clear - P;lia)) as Sq2. pose proof (p4_Lp p) as L1. pose proof (p4_Lp (2*p)) as L2.
 replace (wide p) with (S (2*p)) in S1 by (unfold wide;lia). rewrite !fourS in S1. rewrite fourS in L1,L2.
 assert (Cost:(BQ (2*p+3)<=2*p4 p /\ BQ (2*p+3+S (S p))<=2*p4 p /\ BQ (3+(2*p+3+S (S p)))<=2*p4 p)%Z) by (unfold BQ,passesZ;clear - Sq P;nia).
 assert (Fee:(BQ (3+(2*p+3+S (S p))+2*p)<=2*p4 (2*p)-2)%Z) by (unfold BQ,passesZ;clear - Sq2 P;nia). clear L1 Sq Sq2.
 pose proof (lin3e216_room.compare_p4 4 (2*p) ltac:(lia)) as Big. change (p4 4) with 256%Z in Big.
 pose proof (lin3e216_room.compare_p4 p (2*p) ltac:(lia)) as Up. pose proof (fourS p) as Fp. pose proof (fourS (S p)) as Fp2. pose proof (four_pos p) as Zp.
 destruct (train_step 5 (2*p) K1 1 (2*p+3) b0 s (S (S p)) Short h KV 1 (3+(2*p+3+S (S p))) (rN (N.of_nat h)) ltac:(lia) Big ltac:(discriminate) ltac:(clear - P;lia)
   ltac:(clear - Cost Fp Fp2 Zp;lia) M ltac:(clear - Cost S1 Up Big;lia) eq_refl) as (d2 & R2 & N2 & W2).
 replace (rN (N.of_nat h)) with 1 in N2 by (unfold rN;clear - M1;lia).
 set (g:=N.of_nat (6*Lp (2*p))). assert (G2:rN g=2 /\ (4*p4 (2*p)<=Z.of_N g<=8*p4 (2*p))%Z) by (unfold rN,g;clear - L2 Big;lia).
 destruct (read_low 5 (p4 (2*p)) KV 1 (3+(2*p+3+S (S p))) 1 d2 Mark g K1 0 (3+(2*p+3+S (S p))) (4+rN g mod 2) ltac:(lia) Big ltac:(clear;lia) N2 ltac:(clear - Cost Up G2 Big;lia) eq_refl) as (d3 & R3 & N3 & W3).
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ R2 R3) as Go. cbv beta in Go. unfold g in Go. rewrite !Nat2N.id in Go.
 destruct (pass_word _ _ _ _ _ _ (train Long (2*p) f r) _ Go Hold) as (c1 & Run1 & Hold1).
 destruct (train_death 5 (2*p) K1 0 (3+(2*p+3+S (S p))) _ d3 (2*p) Long KE 2 _ l f r c1 ltac:(lia) ltac:(clear - P;lia) ltac:(discriminate) ltac:(clear - P;lia)
   Fee N3 (W3 (W2 L)) (fun _=>eq_refl) ltac:(replace (2+(3+(2*p+3+S (S p))+2*p)) with e by (unfold e,next_size,end_size,tsize;lia);exact Pay) Hold1) as (v & b & (V & F) & Run2).
 replace (2+(3+(2*p+3+S (S p))+2*p)) with e in * by (unfold e,next_size,end_size,tsize;lia).
 exists v,b. split;[|split;[exact F|exact (progress_evstep_trans _ _ _ _ Run (evstep_trans _ _ _ _ Run1 Run2))]].
 split;[exact (proj1 V)|]. pose proof (mass_formula (S (S p))) as Mass. rewrite !fourS in Mass.
 pose proof (early_width ka (S (S i)) H ltac:(lia)) as Wid. fold p in Wid,U. rewrite (fourS e) in V |- *.
 pose proof (lin3e216_room.compare_p4 (6+2*p) e ltac:(clear;unfold e,next_size,end_size,tsize;lia)) as Far. rewrite p4plus in Far. change (p4 6) with 4096%Z in Far.
 pose proof (lin3e38_lvk.p4_lin p ltac:(clear - P;lia)) as Lin. rewrite <-p4_eq in Lin.
 change (length (cells Mark)) with 6 in V. change (length (cells Short)) with 14 in V.
 clear - V U Wid Mass S1 L2 Far Up P Fp Lin. lia.
Qed.
(* A level without a regular start dies in the gap before that marker. *)
Theorem bounded_drop ka i h u :
 3<=ka -> i<=1 -> (2*power (tsize (P0K ka))<=Z.of_nat h)%Z ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z ->
 let p:=P0K ka in forall l r, exists v b,
 (p4 (S (tsize p))<=Z.of_nat v<=3*p4 (S (tsize p)))%Z /\
 (p4 (tsize p)<=Z.of_nat b)%Z /\ b<=h /\
 input ka (S (S i)) u l (openTrain Short (PbK ka) h (mk6 *> r)) -[tm]->+
 lin3t_round.CHr l [2;v] [Tp] (openTrain Wide (tsize p-1) b (mk6 *> r)).
Proof.
 intros H K D U p l r. fold p in D.
 destruct (opening ka i u H K U) as (b0 & s & M & L & Start). fold p in M,Start.
 destruct (Start h l (mk6 *> r)) as (c0 & Run & Hold). clear Start.
 assert (P:40<=p) by (unfold p;pose proof (PZ ka H);pose proof (lZ ka H);lia). pose proof (scale_square p ltac:(clear - P;lia)) as Sq.
 replace (tsize p) with (3+(2*p+3+S (S p))) in * by (unfold tsize;lia). set (e:=3+(2*p+3+S (S p))) in *.
 pose proof (four_pos e) as Ze. assert (Pe:power e=(64*p4 e)%Z) by (unfold power;rewrite <-p4_eq,Nat.add_comm,p4plus;reflexivity).
 assert (Pay:(power e<=Z.of_nat h)%Z) by (clear - D Pe Ze;lia).
 assert (Fee:(BQ (2*p+3+S (S p))<=2*p4 (S (S p))-2)%Z) by (rewrite !fourS;unfold BQ,passesZ;clear - Sq P;nia).
 destruct (train_death 5 (2*p) K1 1 (2*p+3) b0 s (S (S p)) Short KV 3 _ l h (mk6 *> r) c0 ltac:(lia) ltac:(clear - P;lia) ltac:(discriminate) ltac:(clear - P;lia)
   Fee M L (fun _=>eq_refl) Pay Hold) as (v & b & (Hv & Hb) & Run2). fold e in Hv,Hb.
 exists v,b. pose proof (early_width ka (S (S i)) H ltac:(lia)) as Wid. fold p in Wid,U.
 pose proof (lin3e216_room.compare_p4 (4+S p) e ltac:(unfold e;lia)) as Far. rewrite p4plus in Far. change (p4 4) with 256%Z in Far.
 split;[rewrite (fourS e) in *;lia|]. split;[lia|]. split;[clear - Hb;lia|exact (progress_evstep_trans _ _ _ _ Run Run2)].
Qed.
End lin3e359_cross.

Module lin3e208_count.
Import lin3e35_kap lin3e196_spill lin3e196_short lin3e93_sweep lin3e484_width.
Local Open Scope nat_scope.
Lemma budget ka i n :
 3<=ka -> i<12*ka ->
 n<=atB ka i ->
 (Z.of_nat n<=10*p4 (S (P0K ka)))%Z.
Proof.
 intros A B H. unfold atB in H. pose proof (width_bound ka (S i) A ltac:(lia)) as W.
 pose proof (first_room ka (S i) A ltac:(lia)). pose proof (gap_range ka i A B). lia.
Qed.
End lin3e208_count.

Module lin3h17_parent.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e35_kap lin3e36_res lin3e17_val lin3e82_word lin3e107_cfold lin3d25_train
 lin3c3_marker lin3e96_ind lin3e451_pairs lin3e105_skel lin3e111_marg lin3e123_tg lin3e126_read lin3e213_contact lin3e213_train lin3e714_reserve
 lin3e714_read lin3e714_step lin3e714_train lin3e366_drop lin3e136_gap lin3e196_short lin3e196_spill lin3e196_born lin3e197_turn
 lin3e197_bounds lin3e204_marker lin3e204_body lin3e204_room lin3e204_normal lin3e208_count.
Local Open Scope Z_scope. Local Open Scope nat_scope.
(* The register that the opening pair leaves is read exactly up to the word it drops. The next one starts in the middle of its range,
   crosses the train behind it and keeps a margin of a fifth. *)
Theorem first_exit ka i : 3<=ka -> i<12*ka -> let p:=P0K ka in let G:=left_gap ka i in
 exists s B,(margin 5 (p4 (p-3)) K1 1 (2*p+1) 0 s /\ lower s) /\ (Z.of_nat B mod 4=3 /\ Z.of_nat B<=16*p4 p)%Z /\
 forall l r,exists x d,(15*p4 p<=2*Z.of_nat x<=20*p4 p)%Z /\ launch p l G (trainR (dts p) (Db *> r)) -[tm]->+ d /\ holding s B (ls l [2;x]) r d.
Proof.
 intros K I p G. pose proof (enabled ka i K ltac:(lia)) as H. fold p G in H.
 assert (P:N.to_nat 487<=p) by (unfold p;pose proof (PZ ka K);pose proof (lZ ka K);lia).
 pose proof (first_room ka i K ltac:(lia)) as (S0' & S1'). fold p in S0',S1'. pose proof (first_scale p ltac:(lia)) as Fs. pose proof (p4_Lp p) as Lz.
 destruct (fresh_word p ltac:(lia)) as (Code & _ & NW & LW & _ & EW). rewrite <- p4_eq in EW. pose proof (fresh_cells p ltac:(lia)) as Cw.
 pose proof (lin3e38_lvk.p4_lin (p-3) ltac:(lia)) as Lin. rewrite <-p4_eq in Lin.
 assert (Z0:p4 p=(64*p4 (p-3))%Z) by (replace p with (3+(p-3)) at 1 by lia;rewrite p4plus;reflexivity).
 pose proof (shrink_info p G H) as Sv. set (V:=afterI p G) in *. rewrite fourS in *. set (z:=p4 (p-3)) in *.
 assert (Gz:(Z.of_nat G=6*Z.of_nat (Lp p)-4-(lin3e451_pairs.strength ka i+3*Z.of_nat p+7))%Z) by (unfold G,left_gap,farGap,first_price;fold p;clear - S0' S1' Lz P;lia).
 assert (Vb:(128*z<=V<=145*z /\ V mod 4=2)%Z) by (unfold V,afterI,surplus;rewrite fourS;clear - EW Cw Gz Lz Z0 S0' S1' Fs Lin P;lia).
 assert (GZ:(15*p4 p<=2*Z.of_nat G /\ Z.of_nat G+Z.of_nat (gap1 p)+4<=10*p4 p)%Z) by (clear - Gz S0' S1' Fs Lz;lia).
 clear Gz S0' S1' Fs Lz Cw.
 assert (M0:margin 5 z KE 1 p 2 (KE,[0],p,V)).
 { split;[repeat split;left;split;[clear;lia|clear - Vb;unfold bres;lia]|]. exists (100*z)%Z.
   unfold lin3e111_marg.zl,lin3e111_marg.Mg,lin3xs6_rel.dn,lin3xs6_rel.nu,lin3xs6_rel.keep. cbn [isV]. rewrite Z0. clear - Vb;split;[split|];lia. }
 assert (Z1:(256<=z)%Z) by (clear - Lin P;lia).
 destruct (unit_low 5 (p-3) KE 1 p 2 _ (p-1) ltac:(discriminate) Z1 ltac:(discriminate) ltac:(clear - P;lia) ltac:(clear;cbn;lia) M0) as (d1 & T1 & M1 & L1).
 destruct (read_margin 5 z KE 1 (p+(p-1)) 2 d1 Short 0%N ltac:(discriminate) Z1 M1 ltac:(clear - Z1;lia)) as (c0 & J & Go).
 assert (c0=2) by (clear - J;unfold bokP in J;lia). subst c0. destruct (Go _ eq_refl ltac:(clear;cbn;lia)) as (s & R1 & Ms & Ls). clear Go.
 change (margin 5 z K1 1 (2+(p+(p-1))-0) 0 s) in Ms. replace (2+(p+(p-1))-0) with (2*p+1) in Ms by (clear - P;lia).
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ T1 R1) as End. cbv beta in End. rewrite dts_dtsN in End.
 set (B0:=2+cl KE [0] (wFresh p)+shrink p G). assert (Ev:Eh [0] (wFresh p)=(V+Z.of_N (N.of_nat (shrink p G)))%Z) by (unfold Eh;cbn [hv];clear - Sv;lia).
 assert (Eg:2+clS (KE,[0],p,V) (wFresh p)+N.to_nat (N.of_nat (shrink p G))=B0) by (rewrite Nat2N.id;reflexivity).
 exists s. eexists. split;[exact (conj Ms (Ls (L1 eq_refl)))|]. split;cycle 1.
 - intros l r. replace (dts p) with (gap1 p::dts (p-1)) by (replace p with (S (p-1)) at 3 by (clear - P;lia);reflexivity).
   destruct (one_descent p G H l (trainR (dts (p-1)) (Db *> r))) as (x & T & D). exists x.
   destruct (pass_word _ _ _ _ B0 (ls l [2;x]) r _ End
     (ex_intro _ (wFresh p) (ex_intro _ (N.of_nat (shrink p G)) (ex_intro _ 2 (conj (conj NW (conj LW (conj eq_refl Ev))) (conj Eg eq_refl)))))) as (d & Run & Hold).
   exists d. split;[clear - D GZ;lia|]. split;[|exact Hold].
   eapply progress_evstep_trans;[exact T|]. refine (eq_ind _ (fun a=>a -[tm]->* d) Run _ _).
   unfold launch. rewrite Code,Nat2N.id. reflexivity.
 - pose proof (mass_formula (p-1)) as Mass. pose proof (fourS (p-1)) as F1. replace (S (p-1)) with p in F1 by (clear - P;lia).
   assert (Eb:(Z.of_nat B0+V=4*p4 p+4*Z.of_nat p+3)%Z).
   { unfold B0. rewrite cl_P,LW by (discriminate || reflexivity). cbn [hc kT tlen tc length]. lia. }
   change (length (cells Short)) with 14. change (N.to_nat 0) with 0. change (tlenN (dtsN (p-1))) with (trainMass (p-1)).
   clear - Vb Mass F1 Eb Z0 Lin P. lia.
Qed.
(* The parent reads the gap that the first death left in its frame, one marker and the next gap, and dies there. Its value is near the
   middle of its range as well. *)
Theorem back_to_parent ka i U n x y : 3<=ka -> i<12*ka -> opening_data ka i U n -> let p:=P0K ka in
 (15*p4 p<=2*Z.of_nat x<=20*p4 p)%Z -> (256*p4 (S p)<=Z.of_nat y)%Z -> forall l r, exists u h,
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S p))%Z /\ (Z.of_nat y-64*p4 (S p)<=Z.of_nat h<=Z.of_nat y)%Z /\ (Z.of_nat h mod 4=(Z.of_nat y-2) mod 4)%Z /\
 lin3t_round.CHr (ls (ls l (frame U++[0;3+n])) [2;x]) [2;y] [Tp] r -[tm]->*
 lin3t_round.CHr l [2;u] [Tp] (openTrain Short (PbK ka) h (mk6 *> r)).
Proof.
 intros K I (LU & EU & Nt) p X Y l r. set (q:=PbK ka) in *. change q with (S p) in *.
 assert (P:N.to_nat 487<=p) by (unfold p;pose proof (PZ ka K);pose proof (lZ ka K);lia).
 pose proof (first_room ka (S i) K ltac:(lia)) as (S1 & S2). fold p in S1,S2. pose proof (gap_range ka i K I) as (G1 & G2). pose proof (budget ka i n K I Nt) as N10. fold p in N10.
 pose proof (lin3e38_lvk.p4_lin (p-3) ltac:(lia)) as Lin. rewrite <-p4_eq in Lin.
 assert (Z0:p4 p=(64*p4 (p-3))%Z) by (replace p with (3+(p-3)) at 1 by lia;rewrite p4plus;reflexivity).
 change (PbK ka) with (S p) in G1,G2. rewrite !fourS in *. set (z:=p4 (p-3)) in *.
 assert (Vb:(0<atV ka i<=4*z)%Z) by (unfold atV;lia). set (V:=atV ka i) in *.
 clear S1 S2 G1 G2. set (I0:=(p4 (S (S p))-4-2*V-Z.of_nat (x-2))%Z).
 destruct (resume_word (S p) V U (x-2) I0 ltac:(lia) LU EU ltac:(lia) ltac:(unfold debit,passes;clear - X Lin Z0 P;lia) eq_refl ltac:(unfold I0;rewrite !fourS;clear - X Vb Z0;lia)) as (W & G & k & M & Cost & R).
 assert (Mg0:margin 5 z KE 1 (S p) (bres I0) (KE,[0],S p,I0)).
 { split;[repeat split;left;exact (conj (bres_lt _) eq_refl)|]. exists (300*z)%Z.
   unfold lin3e111_marg.zl,lin3e111_marg.Mg,lin3xs6_rel.dn,lin3xs6_rel.nu,lin3xs6_rel.keep. cbn [isV]. unfold I0. rewrite !fourS,Z0. clear - Vb X Z0;split;[split|];lia. }
 assert (Z1:(256<=z)%Z) by (clear - Lin P;lia). pose proof (BQ_ge (S p)) as Bp. set (a:=Z.to_nat (BQ (S p))). assert (Ea:Z.of_nat a=(104*Z.of_nat p+560)%Z) by (unfold a,BQ,passesZ;clear;lia).
 assert (Fee:(mkGc KE (bres I0) (S p)<=Z.of_N (N.of_nat a))%Z) by (unfold mkGc;clear - Ea Bp;destruct (bres I0) as [|[|[|[|[|]]]]];unfold BQ,passesZ in *;lia).
 destruct (marker_low 5 z KE 1 (S p) (bres I0) _ (N.of_nat a) ltac:(discriminate) Z1 ltac:(discriminate) Mg0 Fee ltac:(clear - Ea Lin P;lia)) as (d & Rd & Md & Ld).
 destruct (pass_word _ _ _ _ _ l ([S0]^^(y-2-a) *> mk6 *> r) _ Rd
   (ex_intro _ W (ex_intro _ G (ex_intro _ (3*k+(3+n)) (conj M (conj eq_refl eq_refl)))))) as (d1 & Run1 & Hold).
 destruct (register_dies 5 z KE (S (S p)) _ d _ l (y-2-a) (mk6 *> r) d1 ltac:(discriminate) Z1 Md (Ld eq_refl) ltac:(rewrite !fourS;clear - Y Ea Lin Z0;lia) Hold) as (u & h & (Bu & Bh) & Res & Run2).
 exists u,h. change (S (PbK ka)) with (S (S p)). rewrite !fourS in *.
 assert (A:a+3<=y /\ 3<=x) by (clear - X Y Ea Lin Z0 P;lia).
 split;[cbn [clS] in Bu;change (length (cells Mark)) with 6 in Bu;rewrite Nat2N.id in Bu;pose proof (BQ_ge (S (S p))) as Bq;clear - Bu Bq Cost N10 X Ea Lin Z0 P;lia|]. split;[clear - Bh Ea Lin Z0 P A;lia|].
 clear - A Res R Run1 Run2. split.
 - destruct (Res (rN_lt _)) as (_ & E). rewrite E. clear - A. unfold rN. lia.
 - eapply evstep_trans;[|eapply evstep_trans;[|exact Run2]].
   + rewrite lin3d27_death.CHr_ls,lin3d27_death.CHr_ls.
     exact (lin3w_wipe.resume_parent l (3+n) (frame U) [2;y;2;x] [Tp] r ltac:(clear - A;repeat constructor;lia) (frame_safe U) eq_refl).
   + change (resume l (frame U) (3+n) x y r -[tm]->* d1). unfold frame. rewrite body by (clear - A;lia). eapply evstep_trans;[apply R|].
     refine (eq_ind _ (fun a0=>a0 -[tm]->* d1) Run1 _ _). rewrite post_split by (clear - A;lia). unfold cfgS. do 2 f_equal.
     change (cells Mark) with mk6. rewrite <-zeros_add,Nat2N.id. do 3 f_equal. clear - A. lia.
Qed.
(* The start of a line up to the register behind the first train. *)
Theorem line_exit m (irr:bool) : let ka:=S m+2 in let p:=P0K ka in let i:=if irr then 1 else 0 in
 exists U n s B,opening_data ka i U n /\ (margin 5 (p4 (p-3)) K1 1 (2*p+1) 0 s /\ lower s) /\ (Z.of_nat B mod 4=3 /\ Z.of_nat B<=16*p4 p)%Z /\
 forall gd R,exists x d,(15*p4 p<=2*Z.of_nat x<=20*p4 p)%Z /\ DthAt m irr gd R -[tm]->+ d /\
  holding s B (ls (ls (leftFrom ka (i+2) (Lres m)) (frame U++[0;3+n])) [2;x]) ([S0]^^gd *> R) d.
Proof.
 intros ka p i. assert (H:3<=ka) by (unfold ka;lia). assert (I:i<12*ka) by (unfold i;destruct irr;lia).
 destruct (open_pair ka i H I) as (U & n & D & T). destruct (first_exit ka i H I) as (s & B & M & Bs & Go). fold p in M,Bs,Go.
 exists U,n,s,B. split;[exact D|]. split;[exact M|]. split;[exact Bs|]. intros gd R.
 destruct (Go (ls (leftFrom ka (i+2) (Lres m)) (frame U++[0;3+n])) ([S0]^^gd *> R)) as (x & d & X & Run & Hold). exists x,d. split;[exact X|]. split;[|exact Hold].
 eapply progress_trans;[|exact Run].
 unfold DthAt. cbv zeta. fold ka i. rewrite (left_pair ka i _ H) by (apply lin3e78_old.early_fits;lia).
 pose proof (lin3c1_entry.Lp_ge5 p ltac:(unfold p,P0K;lia)) as L5.
 eapply evstep_progress_trans;[exact (lin3e12_fall.result_run _ _ _ _ _ (lin3e12_fall.result_dies false tE p _ ltac:(discriminate)))|].
 replace (6*Lp p) with (4+Z.to_nat (6*Z.of_nat (Lp p)-4)) by lia. rewrite lin3b1_jump.zeros_add.
 apply (T (leftFrom ka (i+2) (Lres m)) (6*Z.of_nat (Lp p)-4)%Z (train Short p gd R)). rewrite p4_Lp. fold p. lia.
Qed.
End lin3h17_parent.

Module lin3e407_stack.
Import lin3r_rules lin3e35_kap lin3e96_ind lin3e17_any lin3e197_dash lin3e93_sweep lin3d25_train lin3d28_dd lin3e451_pairs.
Local Open Scope Z_scope. Local Open Scope nat_scope.
(* The gap g keeps at least d and never exceeds the first gap gd. *)
Definition regular_window m R d gd src :=
 let ka:=S m+2 in let p:=P0K ka in
 exists u h g, (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S p))%Z /\
 (p4 (wide p)<=Z.of_nat h<=3*p4 (S (wide p)) /\ Z.of_nat h mod 4=1)%Z /\ (d<=Z.of_nat g)%Z /\ g<=gd /\
 src -[tm]->+ lin3t_round.CHr (leftFrom ka 2 (Lres m)) [2;u] [lin3r_round.Tp] (openTrain Short (PbK ka) h (lin3c3_marker.mk6 *> openTrain Long (wide p-1) g R)).
End lin3e407_stack.
