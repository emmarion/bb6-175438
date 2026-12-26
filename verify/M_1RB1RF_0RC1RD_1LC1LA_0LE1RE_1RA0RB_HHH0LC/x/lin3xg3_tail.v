(* lin3xg3_tail (written by work/lin3xg3/gen_stop.py): the FOURTH merge falling into its switch child (421 < 15 deficit/4^PK <= 472) on the LINE (any origin flag): the trail behind it, the short word, the room restG and the older word *)
From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3d31_orbit lin3e137_cnt lin3e13_turn lin3e20_asc lin3e20_zone lin3e221_blocks lin3e221_loop lin3e222_child lin3e223_cycle lin3e223_eight lin3e223_place lin3e223_return lin3e223_token lin3e224_balance lin3e224_class lin3e227_relay lin3e308_gate lin3e368_origin lin3e36_res lin3e36_resK lin3e37_lean lin3e672_lean lin3e700_cross lin3e703_balance lin3e703_open lin3e704_hidden lin3e705_price lin3e787_after lin3e787_first lin3e787_stop lin3e83_law lin3e92_inv lin3e93_sweep lin3e96_ind lin3e9_inv lin3f01_tight lin3h05_origin lin3h07_shift lin3h81_walk lin3h94_tail lin3i39_tail lin3r_round lin3r_rules lin3w_wipe lin3x07_fcap.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b2_rle lin3e9_inv lin3e13_turn lin3e20_asc lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e672_lean.
Import ListNotations.
From L3 Require Import lin3e227_relay lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_bridge.freeAt upperP.
From L3 Require Import lin3e93_sweep lin3h05_origin lin3h07_shift lin3h81_walk lin3e223_cycle lin3e700_cross lin3e787_stop lin3e787_first lin3e787_after lin3e221_loop lin3e223_place lin3e223_token lin3e227_relay lin3h94_tail lin3e704_hidden lin3e703_open lin3e703_balance lin3e221_blocks lin3e137_cnt lin3e83_law lin3e308_gate lin3e224_class lin3e92_inv lin3e36_res lin3e36_resK lin3e96_ind lin3e368_origin lin3e37_lean lin3f01_tight lin3e222_child lin3e224_balance.
Local Opaque upperP.
Local Opaque freeAtO.
From L3 Require lin3w45_room lin3w59_switch lin3w59_price lin3e775_walk lin3e775_seed lin3f15_child lin3e701_range lin3f01_enter lin3e326_tokens lin3e35_kap lin3e222_pair lin3xg3_ser.
(* the room left between the short word and the older word at stop cell (i,t) *)
From L3 Require Import lin3e92_crossz lin3b1_jump lin3m2_ahalf lin3e35_kap lin3e222_pair lin3e92_inv lin3e699_pin lin3e787_stop.
Local Open Scope nat_scope.
Definition restG ka i t : nat :=
 Z.to_nat (Z.of_nat (produced ka i t)-4-lin3e775_walk.shortCost (PK ka) (PK ka) (lin3e775_seed.lowStart (PK ka) (remT ka (i+6) (2+S (S t)))))%Z.
Theorem tail_switchO o n Fb Q (Rr:list run) c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S (S (S k))) in let a:=trailIndexO ka o h in
 first_dateO o ka<=Q -> 2*k+12<=cntA (S n) o ->
 fitsK ka (pairBase ka o k+10) ->
 fourthFailure ka j d ->
 (421*4^Z.of_nat (PK ka)<15*lin3e701_range.deficit ka (j+6) (2+S (S d))<=472*4^Z.of_nat (PK ka))%Z ->
 lin3i39_tail.beforeShiftO o n Fb Q (den Rr 0inf) c ->
 exists g G0 Rt dst,c -[tm]->+ dst /\ (L6K ka<=g)%N /\ (Z.of_N g mod 4=0)%Z /\ (Z.of_N g<=64*p4 (upperP ka))%Z /\
  lin3f15_child.rearPrice ka G0 /\ lin3e105_skel.rN (N.of_nat G0-lin3e51_wakef.bneed (2*PK ka+3))=3 /\
  den Rt 0inf=WOv (2*PK ka+3) *> [S0]^^(restG ka j d) *> lin3e222_pair.olderGap ka G0 (den Rr 0inf) /\
  tailAtO o n (Lres (S n) Fb) h a (S (S (S d))) g Rt dst.
Proof.
 intros ka k j d h a L Room2 F Test4 Band (A & s & x & Bs & a0 & R0 & C & G & Ge & Gap & ->).
 fold ka in A,C.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct (next_date o Q) as (Nk & Ni & Nt).
 pose proof (index_line o Q) as Id.
 assert (H0:i0K ka+4<=firstIndex o k).
 { pose proof L as L'. apply correct_dateO in L'. unfold firstIndex,k,pairsO,i0K.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 pose proof Test4 as Test.
 pose proof (proj1 Test) as M1. pose proof (proj1 M1) as One.
 assert (Count:2*fourMore k<=cntA (S n) o) by (unfold fourMore;lia).
 rewrite <- (lin3e13_turn.rs_tl0_rep (N.to_nat (a0-2)) _) in Gap.
 assert (Ej:nextEight (indexO o Q+8)=firstIndex o k).
 { unfold relayIndex in Id. unfold nextEight,k. lia. }
 destruct (place_first n o k _ (indexO o Q+8) (S (S (countO o Q))) (Lres (S n) Fb) (den R0 0inf)
    s x (repeat Tp (S (N.to_nat (a0-2)))) Bs _
    H0 ltac:(unfold nextEight in Ej;lia) Count F (le_n _) A One C eq_refl G Gap) as (Bound & mid & Move & Placed).
 fold ka j d in Bound,Placed,Move.
 set (w:=lowerGap ka j d (bigToken s x)) in *.
 destruct (run_after_first n o k _ d w (Lres (S n) Fb) (den Rr 0inf) mid MergeFour ltac:(fold ka;lia) Count F (le_n _)
   ltac:(fold ka;rewrite <-Ej;exact Test) ltac:(fold ka;rewrite <-Ej;exact One) Bound Placed) as (mid2 & Move2 & After).
 cbv beta iota zeta delta [afterFirst lin3e700_cross.fourthArrival] in After. fold ka in After. rewrite <-Ej in After. fold j w in After.
 destruct After as (_ & Data & ->).
 set (g0:=cycleRear ka j d w) in *.
 destruct Test4 as (M1' & M2 & E4 & En & NoPay).
 destruct (lin3w45_room.produced_room ka j d K M2 E4) as [W4 Wc]. cbv zeta in W4,Wc.
 assert (W4n:(4100<=produced ka j d)%nat) by lia. clear W4.
 destruct (lin3xg3_ser.series_switchO o n Q (L6K ka) L Room2 En NoPay (N.le_refl _)) as (_ & (A4 & X & Ex & P2) & V2).
 cbv zeta in A4,X,Ex,P2,V2. fold ka k j d in A4,X,Ex,P2,V2. fold h in A4,X,Ex,P2. fold a in A4,X,Ex,P2.
 assert (Facts:i0K ka+(a-2)=j+6 /\ a<=pairBase ka o k+10).
 { pose proof L as L'. apply correct_dateO in L'. unfold a,trailIndexO,pairBase,h,firstIndex,k,pairsO,j,nextEight,indexO,i0K in *.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 destruct Facts as (Ei & Ea).
 pose proof (lin3w59_switch.base_switchWX ka (j+6) (S (S d)) K V2 Data Band) as Guard.
 destruct (Guard (restAt ka o (cntA (S n) o) (fourMore k) (Lres (S n) Fb)) (produced ka j d) (lin3f01_enter.olderRuns ka g0 Rr) W4n
   ltac:(unfold lin3e774_residue.scale;lia)) as (g & Rt & Pay & G4 & GU & U2 & S4 & Sc0 & Rest & Path).
 assert (Cap:(capK ka<=tokJ ka (j+6) (2+S (S d)))%Z) by exact (proj2 En).
 pose proof (lin3e326_tokens.truncated_walk ka (pairBase ka o k+10) a (S (S (S d))) g Rt
    (restAt ka o (cntA (S n) o) (fourMore k) (Lres (S n) Fb)) K F ltac:(lia) ltac:(lia)) as Start.
 cbv zeta in Start. rewrite Ei in Start.
 replace (S (S (S d))+1) with (2+S (S d)) in Start by lia.
 specialize (Start V2 Cap).
 assert (N:2*h+4<=cntA (S n) o) by (unfold h;lia).
 assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 assert (Price:(2^pK ka<=1280*Yq ka (i0K ka+(a-2)) (2+S (S (S d))))%Z) by lia.
 assert (Fits:headFitsO o n h (S (S (S d)))).
 { unfold headFitsO. fold ka.
   set (m:=S n) in *. set (u:=turnsLeftO o m h) in *.
   assert (M:m+3=ka) by (unfold m,ka,level;lia).
   destruct (turns_specO o m h N) as (U & Lc). fold u in U,Lc.
   set (i:=i0K ka+(a-2)) in *.
   assert (Z0:cntA m o+origin o=i0K ka+a+2*u+leftCountO o m) by (unfold firstIndex in X;lia).
   pose proof (align_lastO o m i u ltac:(unfold i;lia)) as Al. rewrite M in Al.
   destruct (seed_casesO o m) as (B & D). rewrite M in D.
   destruct u as [|v];[lia|]. replace (S v-1) with v by lia.
   apply slack_room. unfold firstCount.
   exact (lin3e705_price.count_room ka i (S (S (S d))) _ _ v B D ltac:(lia) Ex Al P2). }
 destruct (finish_crossO o n (Lres (S n) Fb) h a (S (S (S d))) g Rt _ A4 ltac:(lia) X N Ex Price Fits Pay Start)
   as (dst & Run & End).
 destruct (lin3w59_price.rear_price_base ka (indexO o Q+8) (S (S (countO o Q))) s x K A C (conj M1' (conj M2 E4))) as (RP & RN).
 exists g,g0,Rt,dst.
 split.
 { refine (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ _ Move2) _) Run).
   - unfold Walk,freeLeftO. fold ka. rewrite (proj2 (Nat.ltb_ge _ _) L).
     unfold lin3w_wipe.CHr in Move.
     pose proof (lin3r_round.rs_repP (S (N.to_nat (a0-2))) [] (den R0 0inf)) as U.
     rewrite app_nil_r in U. rewrite U in Move.
     replace (N.to_nat a0) with (S (S (N.to_nat (a0-2)))) by lia.
     replace (S (S (S (S (countO o Q))))) with (twoExtra (S (S (countO o Q)))) by (unfold twoExtra;lia).
     exact Move.
   - rewrite (lin3f01_enter.older_runs ka g0 Rr) in Path. exact Path. }
 split;[exact Pay|]. split;[exact G4|]. split;[lia|]. split;[exact RP|]. split;[exact RN|].
 split;[rewrite Rest,(lin3f01_enter.older_runs ka g0 Rr);reflexivity|exact End].
Qed.
