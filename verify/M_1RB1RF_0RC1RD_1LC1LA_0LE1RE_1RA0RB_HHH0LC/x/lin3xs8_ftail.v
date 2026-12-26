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
From L3 Require lin3xs8_full lin3xs8_cap lin3xs8_bal.
Local Open Scope nat_scope.
Lemma left_next o n Fb Q : let ka:=level n in let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 first_dateO o ka<=S Q ->
 freeLeftO o n Fb (S Q)=ls (restAt ka o (cntA (S n) o) (fourMore (pairsO o Q)) (Lres (S n) Fb)) (btoks (blocks ka (j+6) (S (S d)))).
Proof.
 intros ka j d L2. destruct (next_date o Q) as (Nk & Ni & Nt).
 unfold freeLeftO. fold ka. rewrite (proj2 (Nat.ltb_ge _ _) L2). cbv zeta. rewrite Nk.
 replace (indexO o (S Q)+8+6) with (j+6) by (rewrite Ni;unfold j,nextEight;lia).
 replace (S (S (S (S (countO o (S Q)))))) with (S (S d)) by (rewrite Nt;unfold d,twoExtra;lia).
 reflexivity.
Qed.
Lemma balance_next o ka Q g b : gates ka (indexO o Q+8) (S (S (countO o Q))) -> 3<=ka ->
 (g-b=upperBalance ka (remT ka (indexO o Q+8) (2+S (S (countO o Q)))) (remT ka (nextEight (indexO o Q+8)) (2+twoExtra (S (S (countO o Q))))))%Z ->
 g=(atDateO o ka (S Q)+b)%Z.
Proof.
 intros A K D. destruct (next_date o Q) as (Nk & Ni & Nt).
 unfold atDateO. rewrite Ni,Nt. unfold balanceAt,balanced.
 rewrite <-(lin3e224_class.cycle_shift ka (nextEight (indexO o Q)) (twoExtra (countO o Q)) K A).
 unfold nextEight,twoExtra in *. lia.
Qed.
(* lin3xs8_ftail (gen_line.py from lin3x07_ftail.v): pair site to trail for the full merge, any origin (pinch, fold, child: false; line: true). *)
Theorem tail_fullO o n Fb Q (Rr Y T:list run) z post c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S (S (S k))) in let a:=trailIndexO ka o h in
 first_dateO o ka<=Q -> 2*k+12<=cntA (S n) o ->
 fitsK ka (pairBase ka o k+10) ->
 lin3xs8_full.mergeFull ka j d ->
 lin3i39_tail.beforeShiftO o n Fb Q (den Rr 0inf) c ->
 den Rr 0inf=denZ (upperP ka) z Y ->
 walks (upperP ka) (atDateO o ka (S Q)) z Y post T ->
 exists g dst,c -[tm]->+ dst /\ (L6K ka<=g)%N /\ (Z.of_N g<=64*p4 (upperP ka))%Z /\
  tailAtO o n (Lres (S n) Fb) h a (S (S d)) g (runsZ (upperP ka) post T) dst.
Proof.
 intros ka k j d h a L Room2 F Lift (A & s & x & Bs & a0 & R0 & C & G & Ge & Gap & ->) Er W.
 fold ka in A,C.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct (next_date o Q) as (Nk & Ni & Nt).
 pose proof (index_line o Q) as Id.
 assert (H0:i0K ka+4<=firstIndex o k).
 { pose proof L as L'. apply correct_dateO in L'. unfold firstIndex,k,pairsO,i0K.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 pose proof (proj1 Lift) as Test.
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
 destruct After as (Funded & Data & ->).
 set (g0:=cycleRear ka j d w) in *.
 set (left:=restAt ka o (cntA (S n) o) (fourMore k) (Lres (S n) Fb)) in *.
 destruct (lin3xs8_cap.full_ascend ka j d left (den Rr 0inf) g0 K Lift Funded Data) as (Pos & v & y & Cv & Asc).
 pose proof (lin3xs8_full.full_input ka j d K Lift) as H1.
 pose proof (lin3xs8_bal.carry_balance_w ka _ _ j d s x v y K (ordinary_gates _ _ _ K A) H1 C Cv) as D.
 unfold lin3e223_eight.newGap,lin3e223_return.upperReturn in D. fold w in D. fold g0 in D.
 pose proof (balance_next o ka Q _ _ A K D) as D2. clear D.
 pose proof (proj1 Cv) as I. rewrite upperSize in D2,I.
 destruct (lin3xs8_cap.full_cap ka j d v y K Lift Cv) as (Pay & Cap).
 assert (L2:first_dateO o ka<=S Q) by lia.
 rewrite Er in Asc,Move2.
 unfold ascent in Asc. rewrite upperSize in Asc.
 specialize (W (Z.of_N (bigToken v y)) (N.of_nat (afterChild ka g0)) v y I eq_refl
   ltac:(rewrite nat_N_Z;exact D2)).
 rewrite N2Z.id in W.
 destruct (W _ (lin3h81_walk.finite_leftO o n Fb (S Q))) as (Bs2 & b2 & R2 & Run2 & Ge2 & B2 & Gap2).
 assert (Ec:freeLeftO o n Fb (S Q)=ls left (btoks (blocks ka (j+6) (S (S d))))).
 { exact (left_next o n Fb Q L2). }
 rewrite Ec in Run2.
 assert (Facts:4<=a /\ firstIndex o h=i0K ka+a /\ i0K ka+(a-2)=j+6 /\ a<=pairBase ka o k+10).
 { pose proof L as L'. apply correct_dateO in L'. unfold a,trailIndexO,pairBase,h,firstIndex,k,pairsO,j,nextEight,indexO,i0K in *.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 destruct Facts as (A4 & X & Ei & Ea).
 destruct Lift as ((_ & _ & _ & En & NoPay) & V & _).
 assert (V1:valOKh ka (j+6) (S (S d)+1)) by (unfold valOKh in *;lia).
 pose proof (proj2 (enable_down ka (j+6) _ (S (S d)+1) K En ltac:(lia))) as CapT.
 pose proof (hidden_trail ka (pairBase ka o k+10) a (S (S d)) (bigToken v y-2)%N (runsZ (upperP ka) post T)
    left Bs2 b2 R2 K F ltac:(lia) ltac:(lia)) as Start.
 cbv zeta in Start. rewrite Ei in Start. specialize (Start V1 CapT Ge2 B2 Gap2).
 assert (Exp:expOK (j+6) (2+S (S d))) by exact (valOKh_exp ka K _ _ V).
 assert (P160:(2^pK ka<=160*Yq ka (j+6) (2+S (S d)))%Z).
 { pose proof (proj2 (merge_amount ka (j+6) (S (S d)) K V)) as M.
   unfold lin3e308_gate.amount in M.
   destruct (Z_lt_le_dec (160*Yq ka (j+6) (2+S (S d))) (2^pK ka)) as [Lt|Le];[exfalso;exact (NoPay (M Lt))|exact Le]. }
 assert (P0:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 rewrite <-Ei in Exp,P160.
 assert (N:2*h+4<=cntA (S n) o) by (unfold h;lia).
 assert (Price:(2^pK ka<=1280*Yq ka (i0K ka+(a-2)) (2+S (S d)))%Z) by lia.
 assert (Fits:headFitsO o n h (S (S d))).
 { unfold headFitsO. fold ka.
   set (m:=S n) in *. set (u:=turnsLeftO o m h) in *.
   assert (M:m+3=ka) by (unfold m,ka,level;lia).
   destruct (turns_specO o m h N) as (U & Lc). fold u in U,Lc.
   set (i:=i0K ka+(a-2)) in *.
   assert (Z0:cntA m o+origin o=i0K ka+a+2*u+leftCountO o m) by (unfold firstIndex in X;lia).
   pose proof (align_lastO o m i u ltac:(unfold i;lia)) as Al. rewrite M in Al.
   destruct (seed_casesO o m) as (B & D0). rewrite M in D0.
   destruct u as [|v0];[lia|]. replace (S v0-1) with v0 by lia.
   apply slack_room. unfold firstCount.
   exact (lin3e705_price.count_room ka i (S (S d)) _ _ v0 B D0 ltac:(lia) Exp Al P160). }
 destruct (finish_crossO o n (Lres (S n) Fb) h a (S (S d)) _ _ _ A4 ltac:(lia) X N Exp Price Fits Pay Start)
   as (dst & Run & End).
 exists (bigToken v y-2)%N,dst.
 split;[|split;[exact Pay|split;[exact Cap|exact End]]].
 refine (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ _ Move2) Asc) _) Run).
 - unfold Walk,freeLeftO. fold ka. rewrite (proj2 (Nat.ltb_ge _ _) L).
   unfold lin3w_wipe.CHr in Move.
   pose proof (lin3r_round.rs_repP (S (N.to_nat (a0-2))) [] (den R0 0inf)) as U.
   rewrite app_nil_r in U. rewrite U in Move.
   replace (N.to_nat a0) with (S (S (N.to_nat (a0-2)))) by lia.
   replace (S (S (S (S (countO o Q))))) with (twoExtra (S (S (countO o Q)))) by (unfold twoExtra;lia).
   exact Move.
 - unfold Arr in Run2. rewrite Nat2N.id,lin3d31_orbit.phiO_N in Run2. exact Run2.
Qed.
