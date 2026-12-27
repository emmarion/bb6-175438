(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure d0_to_e12_ret d31_to_e16_pi e110_to_h08_path e115_to_e362_gate e17_to_f74_low
 e184_to_e227_upper e20_to_ex5_tie e213_to_e220_choice e213_to_e221_partial e222_to_e364_carry e224_to_e483_uniform e227_to_e335_child
 e227_to_e610_mature e239_to_e506_start e246_to_h81_walk e252_to_e391_range e259_to_i38_budget e26_to_e485_digits e308_factor_to_test e30_to_e40_chk
 e33_to_e115_p10 e36_to_e78_old e448_to_f23_slots e450_to_xi2_site e477_to_f03_head e491_to_e706_join e499_to_e512_hit e610_to_h07_all
 e650_to_xv4_visit e702_to_xs8_enter e703_balance_to_balance e74_to_e196_spill e83_to_e89_tokj e84_to_zq_form e89_to_e701_range h92_to_x75_band
 m1_to_m2_reent w41_rise_to_tail.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xs8_bal.
(* The balance after a full merge with the wide child test. *)
Import lin3e35_cst lin3e35_kap lin3e20_zone lin3e212_merge lin3e213_pair lin3e216_room lin3e37_lean lin3e92_inv lin3e9_unit lin3e220_merge
 lin3e220_branches lin3m2_ahalf lin3e220_choice lin3e38_l1c lin3e38_cyc lin3e222_guard lin3e222_child lin3e221_full lin3e16_turn lin3e223_place
 lin3e223_token lin3e223_return lin3e223_cycle lin3e223_eight lin3e224_balance lin3e224_rear lin3e703_open lin3e703_balance lin3xs8_carry
 lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem carry_balance_w ka i t j d s m u v :
 (3<=ka)%nat -> carryGates ka i t -> carryWide ka j d ->
 carryData ka i t s m -> carryData ka j d u v ->
 (Z.of_nat (afterChild ka (newGap ka j d s m))-Z.of_N (bOf (above ka) u)=
 upperBalance ka (remT ka i (2+t)) (remT ka j (2+d)))%Z.
Proof.
 intros K H J A B.
 destruct (base_data _ _ _ _ _ K H A) as (L & X & _).
 assert (U:(15*Z.of_N (bOf (above ka) u)=outputPsi ka (remT ka j (2+d))-15*psiO0K ka+15*uEcQK ka)%Z).
 { destruct (base_child _ _ _ K (proj1 J)) as (P & _).
   destruct B as (U' & T & _). rewrite (bOf_psi _ _ U'),<-P,<-T. unfold above,childWidth. lia. }
 pose proof (affine_balance ka _ (remT ka j (2+d)) _ K X) as R.
 unfold newGap,upperReturn. rewrite (base_rear _ _ _ _ K (proj1 J) L).
 clear - U R. lia.
Qed.
End lin3xs8_bal.

Module lin3xs8_ftail.
Import lin3r_rules lin3r_round lin3b2_rle lin3e9_inv lin3e13_turn lin3e20_asc lin3e20_zone lin3e672_lean lin3e93_sweep lin3h05_origin lin3h07_shift
 lin3h81_walk lin3e223_cycle lin3e700_cross lin3e787_stop lin3e787_first lin3e787_after lin3e221_loop lin3e223_place lin3e223_token lin3e227_relay
 lin3h94_tail lin3e704_hidden lin3e703_open lin3e703_balance lin3e221_blocks lin3e137_cnt lin3e83_law lin3e308_gate lin3e224_class lin3e92_inv
 lin3e36_res lin3e36_resK lin3e96_ind lin3e368_origin lin3e37_lean lin3f01_tight lin3e222_child lin3e224_balance.
Local Opaque lin3e525_bridge.freeAt upperP freeAtO.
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
(* From the pair's site to the trail for the full merge, for any origin (pinch, fold, child: false; line: true). *)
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
 assert (Count:2*fourMore k<=cntA (S n) o) by (unfold fourMore;(clear - Room2 k; lia)).
 rewrite <- (lin3e13_turn.rs_tl0_rep (N.to_nat (a0-2)) _) in Gap.
 assert (Ej:nextEight (indexO o Q+8)=firstIndex o k).
 { unfold relayIndex in Id. unfold nextEight,k. lia. }
 destruct (place_first n o k _ (indexO o Q+8) (S (S (countO o Q))) (Lres (S n) Fb) (den R0 0inf)
    s x (repeat Tp (S (N.to_nat (a0-2)))) Bs _
    H0 ltac:(unfold nextEight in Ej;(clear - Ej k;lia)) Count F (le_n _) A One C eq_refl G Gap) as (Bound & mid & Move & Placed).
 fold ka j d in Bound,Placed,Move.
 set (w:=lowerGap ka j d (bigToken s x)) in *.
 destruct (run_after_first n o k _ d w (Lres (S n) Fb) (den Rr 0inf) mid MergeFour ltac:(fold ka;(clear - H0 k ka; lia)) Count F (le_n _)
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
   pose proof (Nat.Div0.mul_div_le ka 2). (clear - Ej H H0 K L' Og a j ka; lia). }
 destruct Facts as (A4 & X & Ei & Ea).
 destruct Lift as ((_ & _ & _ & En & NoPay) & V & _).
 assert (V1:valOKh ka (j+6) (S (S d)+1)) by (unfold valOKh in *;lia).
 pose proof (proj2 (enable_down ka (j+6) _ (S (S d)+1) K En ltac:(clear - d;lia))) as CapT.
 pose proof (hidden_trail ka (pairBase ka o k+10) a (S (S d)) (bigToken v y-2)%N (runsZ (upperP ka) post T)
    left Bs2 b2 R2 K F ltac:(clear - A4 Ea a k ka;lia) ltac:(clear - d;lia)) as Start.
 cbv zeta in Start. rewrite Ei in Start. specialize (Start V1 CapT Ge2 B2 Gap2).
 assert (Exp:expOK (j+6) (2+S (S d))) by exact (valOKh_exp ka K _ _ V).
 assert (P160:(2^pK ka<=160*Yq ka (j+6) (2+S (S d)))%Z).
 { pose proof (proj2 (merge_amount ka (j+6) (S (S d)) K V)) as M.
   unfold lin3e308_gate.amount in M.
   destruct (Z_lt_le_dec (160*Yq ka (j+6) (2+S (S d))) (2^pK ka)) as [Lt|Le];[exfalso;exact (NoPay (M Lt))|exact Le]. }
 assert (P0:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;(first [clear - ka; lia | clear; lia | lia])).
 rewrite <-Ei in Exp,P160.
 assert (N:2*h+4<=cntA (S n) o) by (unfold h;(clear - Room2 k;lia)).
 assert (Price:(2^pK ka<=1280*Yq ka (i0K ka+(a-2)) (2+S (S d)))%Z) by (clear - A4 P0 P160 a d ka;lia).
 assert (Fits:headFitsO o n h (S (S d))).
 { unfold headFitsO. fold ka.
   set (m:=S n) in *. set (u:=turnsLeftO o m h) in *.
   assert (M:m+3=ka) by (unfold m,ka,level;(clear;lia)).
   destruct (turns_specO o m h N) as (U & Lc). fold u in U,Lc.
   set (i:=i0K ka+(a-2)) in *.
   assert (Z0:cntA m o+origin o=i0K ka+a+2*u+leftCountO o m) by (unfold firstIndex in X;(clear - A4 Lc X a h ka m u; lia)).
   pose proof (align_lastO o m i u ltac:(unfold i;(clear - A4 Z0 a ka m u; lia))) as Al. rewrite M in Al.
   destruct (seed_casesO o m) as (B & D0). rewrite M in D0.
   destruct u as [|v0];[(clear - U d ka m; lia)|]. replace (S v0-1) with v0 by (clear - A4 a; lia).
   apply slack_room. unfold firstCount.
   exact (lin3e705_price.count_room ka i (S (S d)) _ _ v0 B D0 ltac:((clear - d; lia)) Exp Al P160). }
 destruct (finish_crossO o n (Lres (S n) Fb) h a (S (S d)) _ _ _ A4 ltac:(clear - d;lia) X N Exp Price Fits Pay Start)
   as (dst & Run & End).
 exists (bigToken v y-2)%N,dst.
 split;[|split;[exact Pay|split;[exact Cap|exact End]]].
 refine (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ _ Move2) Asc) _) Run).
 - unfold Walk,freeLeftO. fold ka. rewrite (proj2 (Nat.ltb_ge _ _) L).
   unfold lin3w_wipe.CHr in Move.
   pose proof (lin3r_round.rs_repP (S (N.to_nat (a0-2))) [] (den R0 0inf)) as U.
   rewrite app_nil_r in U. rewrite U in Move.
   replace (N.to_nat a0) with (S (S (N.to_nat (a0-2)))) by (clear - A4 Ge a; lia).
   replace (S (S (S (S (countO o Q))))) with (twoExtra (S (S (countO o Q)))) by (unfold twoExtra;(clear;lia)).
   exact Move.
 - unfold Arr in Run2. rewrite Nat2N.id,lin3d31_orbit.phiO_N in Run2. exact Run2.
Qed.
End lin3xs8_ftail.

Module lin3xs8_rise.
(* the arrival after the full fourth merge, with the wide child test. *)
Import Individual62 lin3r_rules lin3e221_loop lin3e526_path lin3e700_space lin3e91_chain lin3b2_rle lin3e712_rest lin3e716_rise lin3e787_stop
 lin3e787_pair lin3x07_fcap lin3e224_balance lin3e222_values lin3e9_unit lin3e223_return lin3e223_token lin3xs8_carry lin3xs8_full lin3xs8_cap
 lin3xs8_band lin3xs8_bal lin3e220_choice lin3e703_open lin3e703_balance lin3e224_rear lin3e222_child lin3e222_pair lin3e223_eight lin3e223_place
 lin3b1_jump lin3e9_ret lin3e703_shift lin3e38_k2 lin3e37_lean lin3e213_train lin3e20_asc lin3e20_zone lin3e502_date lin3e9_inv lin3r_round lin3w_wipe
 lin3e223_cycle lin3e227_relay lin3e368_origin lin3e36_res lin3e96_ind lin3e137_cnt lin3e224_class lin3e230_enter lin3e540_touch lin3e92_inv
 lin3e35_kap lin3e38_cyc lin3r13_psi lin3t_round lin3e93_sweep.
Local Opaque previousGaps.
Definition upperArrivalW n Fb Q out c :=
 let ka:=level n in let i:=20+8*Q in let t:=3+2*Q in
 let j:=i+8 in let d:=S (S t) in
 carryWide ka j d /\
 (0<signedM ka (j+6) (2+S (S d)) (produced ka j d))%Z /\
 exists u x Y,carryData ka j d u x /\
 (u<=2*LpN (S (upperP ka)))%N /\
 (p4 (upperP ka)<=2*Z.of_N Y)%Z /\
 (Z.of_N Y-Z.of_N (bOf (S (upperP ka)) u)=atDate ka Q)%Z /\
 c=upAt (upperP ka) (freeLeft n Fb Q) u x Y out.
Definition upWithW n q T c :=
 upperArrivalW n (Fb1R (S n)) (S q) (den (trailRuns (previousGaps (level n) q) T) 0inf) c.

Theorem rise_full n Q rear c :
 let ka:=level n in
 partialSpace n Q -> mergeFull ka (20+8*(Q+2)) (3+2*(Q+2)) ->
 pairSite n Q rear MergeFour c ->
 exists dst,c -[tm]->+ dst /\ upWithW n Q rear dst.
Proof.
 intros ka (L & Count & F) B (A & s & m & C & _ & Bound & Data & Eq).
 fold ka in L,F,A,C,Bound,Data,Eq. assert (K:3<=ka) by (unfold ka,level;lia).
 set (Fb:=Fb1R (S n)) in *.
 set (i:=20+8*Q) in *. set (t:=3+2*Q) in *. set (k:=18+4*Q) in *.
 set (b:=i+8) in *. set (u:=S (S t)) in *.
 set (out:=den (trailRuns (previousGaps ka Q) rear) 0inf) in *.
 assert (E:firstIndex false k=nextEight b) by (unfold firstIndex,k,origin,nextEight,b,i;lia).
 rewrite E in Bound,Data,Eq.
 replace (20+8*(Q+2)) with (nextEight b) in B by (unfold nextEight,b,i;lia).
 replace (3+2*(Q+2)) with (twoExtra u) in B,Bound,Data,Eq by (unfold twoExtra,u,t;lia).
 subst c.
   set (j:=nextEight b) in *. set (d:=twoExtra u) in *.
   set (g:=newGap ka j d s m) in *.
   set (left:=restAt ka false (cntA (S n) false) (fourMore k) (Lres (S n) Fb)).
   destruct (full_ascend ka j d left out g K B Bound Data)
     as (Pos & v & y & T & Asc).
   eexists. split;[exact Asc|].
   pose proof (full_input ka j d K B) as H1.
   pose proof (carry_balance_w _ _ _ _ _ _ _ _ _ K (ordinary_gates _ _ _ K A) H1 C T) as D.
   fold g in D. unfold j,d,nextEight,twoExtra in D. rewrite (cycle_shift ka b u K A) in D.
   pose proof (proj1 T) as I. rewrite upperSize in D,I.
   unfold upWithW,upperArrivalW,freeLeft,atDate. fold ka Fb out.
   rewrite (proj2 (Nat.ltb_ge _ _) (Nat.le_trans _ _ _ L (Nat.le_succ_diag_r Q))).
   replace (20+8*S Q) with b by (unfold b,i;lia).
   replace (3+2*S Q) with u by (unfold u,t;lia).
   replace (18+4*S Q) with (fourMore k) by (unfold fourMore,k;lia).
   split;[exact H1|]. split;[exact Pos|].
   exists v,y,(N.of_nat (afterChild ka g)).
   refine (conj T (conj I (conj _ (conj _ _)))).
   - rewrite nat_N_Z. exact Bound.
   - rewrite nat_N_Z. exact D.
   - unfold ascent,upAt. rewrite upperSize,Nat2N.id,lin3d31_orbit.phiO_N. reflexivity.
Qed.
End lin3xs8_rise.

Module lin3xs8_walk.
(* the walk after the full fourth merge. *)
Import lin3e221_loop lin3r_rules lin3e20_zone lin3e223_place lin3e526_path lin3e672_lean lin3e673_left lin3e540_touch lin3e502_date lin3e703_shift
 lin3e700_space lin3e96_ind lin3e221_blocks lin3e368_origin lin3e137_cnt lin3e36_res lin3e92_inv lin3e703_balance lin3e704_size lin3e704_hidden
 lin3e705_gate lin3e37_lean lin3e710_exact lin3x07_fcap lin3e224_balance lin3e222_child lin3e703_open lin3xs8_carry lin3xs8_full lin3xs8_cap
 lin3xs8_rise lin3e93_sweep.
Local Opaque upperP.
Theorem walk_full_gap n Fb q R z c T post :
 let k:=level n in
 partialSpace n q -> mergeFull k (20+8*(q+2)) (3+2*(q+2)) ->
 upperArrivalW n Fb (S q) (denZ (upperP k) z R) c ->
 walks (upperP k) (atDate k (S q)) z R post T ->
 let g:=externalGap k q in
 (L6K k<=g)%N /\ (15*(Z.of_N g-4)=tokenPrice k q)%Z /\
 exists dst,c -[tm]->+ dst /\ readyWith n Fb q g (runsZ (upperP k) post T) dst.
Proof.
 intros k (L & Count & F) Lift (Gt & _ & s & x & Y & P & J & _ & U & ->) W g.
 pose proof Lift as ((A & B & C & D & _) & V & _).
 assert (K:3<=k) by (unfold k,level;lia).
 pose proof (token_value _ _ _ _ _ _ P) as Z. fold k in Z.
 destruct (base_child _ _ _ K (proj1 Gt)) as (Pp & Mm). rewrite Pp,Mm in Z.
 assert (Pay:(L6K k<=bigToken s x-2)%N).
 { replace (20+8*S q+8) with (20+8*(q+2)) in P by lia. replace (S (S (3+2*S q))) with (3+2*(q+2)) in P by lia.
   exact (proj1 (full_cap k _ _ s x K Lift P)). }
 change (15*(Z.of_N (bigToken s x)-6)=tokenPrice k q)%Z in Z.
 assert (M:(2<=bigToken s x)%N) by (unfold bigToken;lia).
 assert (Exact:g=(bigToken s x-2)%N).
 { unfold g,externalGap. apply N2Z.inj. rewrite Z2N.id by lia. lia. }
 rewrite Exact. split;[exact Pay|].
 split;[(clear - M Z k;lia)|].
 specialize (W (Z.of_N (bigToken s x)) Y s x J eq_refl ltac:(fold k in U;lia)).
 rewrite N2Z.id in W.
 destruct (W _ (finite_left n Fb (S q))) as (Bs & b & R0 & Run & Ge & B2 & Gap).
 eexists. split;[exact Run|].
 unfold readyWith,tailBase,tailPairs,tailWait. fold k.
 set (h:=18+4*q) in *. set (a:=pairBase k false h+10) in *.
 set (i:=20+8*(q+2)+6) in *. set (t:=S (S (3+2*(q+2)))) in *.
 assert (E:i0K k+(a-2)=i).
 { unfold a,pairBase,firstIndex,origin,h,i,i0K. fold k in L. apply correct_date in L.
   pose proof (Nat.Div0.mul_div_le k 2). clear - H K L k;lia. }
 assert (V1:valOKh k i (t+1)) by (unfold valOKh in *;lia).
 pose proof (proj2 (enable_down k i t (t+1) K D ltac:(unfold t;(clear - E a h i k;lia)))) as Cap.
 pose proof (hidden_trail k a a t (bigToken s x-2)%N (runsZ (upperP k) post T)
    (restAt k false (cntA (S n) false) (18+4*S q) (Lres (S n) Fb)) Bs b R0
    K F ltac:(unfold a;lia) ltac:(unfold t;lia)) as End.
 cbv zeta in End. rewrite E in End. specialize (End V1 Cap Ge B2 Gap).
 unfold freeLeft. fold k. fold k in L. rewrite (proj2 (Nat.ltb_ge _ _) (Nat.le_trans _ _ _ L (Nat.le_succ_diag_r q))).
 replace (20+8*S q+8+6) with i by (unfold i;lia).
 replace (S (S (S (S (3+2*S q))))) with t by (unfold t;lia).
 exact End.
Qed.
End lin3xs8_walk.

Module lin3xs8_tail.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e672_lean lin3e540_touch lin3e712_rest lin3e716_rise lin3e37_lean lin3e137_cnt
 lin3e223_place lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e700_space lin3e96_ind lin3e91_chain lin3e787_stop lin3e787_pair lin3f01_trail
 lin3f01_enter lin3f01_site lin3e710_exact lin3e705_gate lin3e703_shift lin3e308_gate lin3x07_fcap lin3w41_rise lin3w41_walk lin3xs8_full lin3xs8_rise
 lin3xs8_walk lin3e93_sweep.
Local Opaque upperP lin3e699_guard.lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll trainRuns olderRuns trailIndex tailAt
 headFits.
Theorem full_tail n q R z c T post :
 let k:=level n in let l:=Lres (S n) (Fb1R (S n)) in
 partialSpace n q -> mergeFull k (20+8*(q+2)) (3+2*(q+2)) ->
 2*(18+4*q)+12<=cntA (S n) false ->
 upperArrivalW n (Fb1R (S n)) (S q) (denZ (upperP k) z R) c ->
 walks (upperP k) (atDate k (S q)) z R post T ->
 let g:=externalGap k q in
 (L6K k<=g)%N /\ (15*(Z.of_N g-4)=tokenPrice k q)%Z /\
 exists dst,c -[tm]->+ dst /\
 tailAt n l (tailPairs q) (tailBase k q) (tailWait q) g (runsZ (upperP k) post T) dst.
Proof.
 intros k l Room Lift Count Up W g.
 destruct (walk_full_gap n (Fb1R (S n)) q R z c T post Room Lift Up W) as (Pay & Ex & mid & Run & Ready).
 fold k g in Pay,Ex,Ready.
 split;[exact Pay|]. split;[exact Ex|].
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & _).
 fold k in K,J,E,I0,F.
 destruct (index_facts k (18+4*q) 4 I0) as (_ & A4 & X & Ei & Ea).
 destruct Lift as ((_ & _ & _ & _ & NoPay) & V & _).
 unfold readyWith in Ready. fold k in Ready.
 unfold tailPairs,tailBase,tailWait in *.
 replace (18+4*S q) with (18+4*q+4) in * by lia.
 set (h:=18+4*q+4) in *. set (a:=pairBase k false (18+4*q)+10) in *.
 set (t:=S (S (3+2*(q+2)))) in *.
 assert (Ea':trailIndex k h=a) by (unfold a;lia).
 rewrite Ea' in A4,X,Ei.
 assert (Ej:i0K k+(a-2)=20+8*(q+2)+6) by lia.
 assert (Exp:expOK (i0K k+(a-2)) (2+t)).
 { rewrite Ej. exact (valOKh_exp k K _ _ V). }
 assert (P160:(2^pK k<=160*Yq k (i0K k+(a-2)) (2+t))%Z).
 { rewrite Ej. pose proof (proj2 (merge_amount k (20+8*(q+2)+6) t K V)) as M.
   unfold lin3e308_gate.amount in M.
   destruct (Z_lt_le_dec (160*Yq k (20+8*(q+2)+6) (2+t)) (2^pK k)) as [Lt|Le];[exfalso;exact (NoPay (M Lt))|exact Le]. }
 assert (N:2*h+4<=cntA (S n) false) by (unfold h;lia).
 pose proof (head_slack n h a t ltac:(clear - A4 a;lia) ltac:(unfold t;(clear - A4 a;lia)) X N Exp P160) as Fits.
 assert (Price:(2^pK k<=1280*Yq k (i0K k+(a-2)) (2+t))%Z).
 { pose proof (Z.pow_pos_nonneg 2 (pK k) ltac:(clear;lia) ltac:(unfold pK;(clear - k;lia))). lia. }
 destruct (finish_cross n l h a t g _ mid ltac:(clear - A4 a;lia) ltac:(unfold t;(clear - A4 a;lia)) X N Exp Price Fits Pay Ready)
   as (dst & Go & End).
 exists dst. exact (conj (progress_evstep_trans _ _ _ _ Run Go) End).
Qed.
Theorem site_full_tail n q rear c z post Y T :
 let k:=level n in let l:=Lres (S n) (Fb1R (S n)) in
 partialSpace n q -> mergeFull k (20+8*(q+2)) (3+2*(q+2)) ->
 2*(18+4*q)+12<=cntA (S n) false ->
 pairSite n q rear MergeFour c ->
 den (trailRuns (previousGaps k q) rear) 0inf=denZ (upperP k) z Y ->
 walks (upperP k) (atDate k (S q)) z Y post T ->
 let g:=externalGap k q in
 exists dst,c -[tm]->+ dst /\ (L6K k<=g)%N /\
 tailAt n l (tailPairs q) (tailBase k q) (tailWait q) g (runsZ (upperP k) post T) dst.
Proof.
 intros k l Room Lift Count Site Eq W g.
 destruct (rise_full n q rear c Room Lift Site) as (mid & Run & Up).
 unfold upWithW in Up. fold k in Up. rewrite Eq in Up.
 destruct (full_tail n q Y z mid T post Room Lift Count Up W) as (Pay & _ & dst & Go & End).
 exists dst. exact (conj (progress_trans _ _ _ _ Run Go) (conj Pay End)).
Qed.
End lin3xs8_tail.
