(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e121_to_e202_path d0_to_e18_cycle d25_to_s5_absorb e137_to_e293_walk e210_to_e690_price e21_to_e196_balance e221_to_e308_gate
 e225_to_e226_exit e227_to_e373_lift e33_to_e509_amount e360_to_e496_extra e494_to_h10_route e74_to_e96_ind e83_to_e105_model e89_to_e493_accept
 e9_to_e16_pi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e525_bridge.
Import lin3e223_cycle lin3e227_relay lin3e368_origin lin3e221_next lin3e228_loop lin3e224_margin lin3e92_crossz lin3h05_origin.
Local Open Scope nat_scope.
Lemma pK_wide k : 3<=k -> (160*Z.of_nat k<=lin3e83_law.pK k)%Z.
Proof.
 intro K. pose proof (uK_l k ltac:(lia)) as Y. unfold lin3e83_law.uK in Y. rewrite pK_l.
 assert (E:(21*Z.of_nat k+1<=4^Z.of_nat k)%Z);[|lia]. clear Y. induction K as [|k K IH];[discriminate|].
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
(* At the first date both gates fit even at the regular opening Q=1, level 4. *)
Lemma date_gatesO o m Q :
 let ka:=S m+2 in 3+Q<=ka -> first_dateO o ka<=Q ->
 let i:=indexO o Q in let t:=countO o Q in
 gates ka i t /\ gates ka (nextEight i) (twoExtra t).
Proof.
 intros ka K D i t. assert (K3:3<=ka) by (unfold ka;lia). pose proof (current_rangeO o ka Q D) as V. apply correct_dateO in D.
 assert (B:window ka i t 2).
 { split;[exact V|]. clear V. pose proof (pK_wide ka K3).
   unfold margin,smallIndex,i,t,indexO,countO. destruct o;cbn [origin] in *;lia. }
 pose proof (window_checks ka i t 2 ltac:(lia) B) as C.
 split.
 - pose proof (C 0 ltac:(lia)) as A. rewrite !Nat.add_0_r in A. exact A.
 - replace (twoExtra t) with (t+2*1) by (unfold twoExtra;lia). exact (C 1 ltac:(lia)).
Qed.
End lin3e525_bridge.

Module lin3e526_path.
Import lin3e96_ind lin3e221_blocks lin3e223_eight lin3e230_enter lin3e497_balance lin3r_round lin3b1_jump lin3e9_unit lin3e9_inv lin3e20_zone
 lin3e223_place lin3e227_relay lin3e368_origin lin3e224_rear lin3e222_child lin3h05_origin lin3e451_pairs.
Local Open Scope nat_scope.
Local Opaque btoks afterChild newGap.
Definition freeLeftO o m Q :=
 let ka:=S m+2 in let i:=indexO o Q in let t:=countO o Q in
 let b:=i+8+6 in let a:=S (S (S (S t))) in
 ls (leftFrom ka (firstIndex o (pairsO o Q)) (Lres m)) (btoks (blocks ka b a)).
Lemma open_upO o m R Q z c :
 let ka:=S m+2 in let i:=indexO o Q in let t:=countO o Q in
 freeAtO o m R Q z c ->
 exists u v Y, carryData ka (i+8) (S (S t)) u v /\
 (u<=2*LpN (S (upperP ka)))%N /\
 (Z.of_N Y-Z.of_N (bOf (S (upperP ka)) u)=balanceAt ka i t)%Z /\
 c=upAt (upperP ka) (freeLeftO o m Q) u v Y (denZ (upperP ka) z R).
Proof.
 intros ka i t (_ & G & s & x & u & v & f & A & C & ->). fold ka i t in G,A,C |- *.
 assert (K:3<=ka) by (unfold ka;lia).
 set (g:=newGap ka (nextEight i) (twoExtra t) s x).
 assert (D:(Z.of_nat (afterChild ka g f)-Z.of_N (bOf (above ka) u)=balanceAt ka i t)%Z).
 { destruct (le_dec (first_dateO o ka) Q) as [L|E].
   - destruct (G L) as [H J]. exact (relay_guard ka i t s x u v f ltac:(lia) H (proj2 (proj1 (proj2 J))) A C).
   - rewrite correct_dateO in E.
     assert (J:2*(2+t)+5<=i /\ i+14<=12*ka).
     { clear - E K. unfold i,t,indexO,countO. destruct o;cbn [origin] in *;lia. }
     exact (relay_balance ka i t s x u v f K J A C). }
 pose proof (proj1 C) as T. rewrite upperSize in D,T.
 exists u,v,(N.of_nat (afterChild ka g f)).
 refine (conj (ex_intro _ f C) (conj T (conj _ _))).
 - lia.
 - unfold ascent,upAt,freeLeftO. rewrite upperSize,Nat2N.id,lin3d31_orbit.phiO_N. reflexivity.
Qed.
End lin3e526_path.

Module lin3e610_place.
Import lin3e221_place lin3r_rules lin3e13_turn lin3e223_place lin3e223_token lin3e494_front lin3e221_cross lin3e227_place lin3e9_inv lin3r_round
 lin3e137_cnt lin3e20_zone lin3e213_pair lin3e224_rear lin3e497_balance lin3e93_sweep lin3e525_bridge lin3h05_origin lin3e368_origin lin3e369_cycle
 lin3e223_cycle lin3e451_pairs lin3e96_ind.
Local Open Scope nat_scope.
(* The destination date Q fixes all four pairs. The last merge
   supplies the band for the child, even at the opening. *)
Theorem shift_return_word o m Q s x R z :
 let ka:=S m+2 in let b:=indexO o Q in let u:=countO o Q in
 let j:=b+8 in let e:=S (S u) in let out:=denZ (upperP ka) z R in
 (3+Q<=ka \/
  (2*pairsO o Q<cntA m o /\ gates ka b u /\ fullGates ka j e)) ->
 carryData ka b u s x ->
 exists dst, ready (ls (leftFrom ka j (Lres m)) (btoks (stripe ka (b+6) e))) ([S0]^^(N.to_nat (bigToken s x-2)) *> out) -[tm]->+ dst /\
  freeAtO o m R Q z dst.
Proof.
 intros ka b u j e out Date C.
 assert (K:3<=ka) by (unfold ka;lia).
 assert (O:origin o<=1) by (destruct o;cbn [origin];lia).
 assert (I:2*(2+u)+5<=b) by (unfold b,u,countO,indexO;lia).
 assert (Tr:3*(2+e)+1<=j) by (unfold j,e,b,u,indexO,countO;lia).
 assert (Range:(b+14<=12*ka /\ 3+Q<=ka) \/
   (2*pairsO o Q<cntA m o /\ gates ka b u /\ fullGates ka j e)).
 { destruct Date as [Early|Late];[left;unfold b,indexO;lia|exact (or_intror Late)]. }
 assert (Count:b+16<=cntA m false).
 { destruct Range as [(J & _)|(J & _)].
   - pose proof (cnt_long m false). unfold ka in *. lia.
   - unfold b,indexO,pairsO,cntA in *. destruct o;cbn [origin] in *;lia. }
 assert (Plan:(3*p4 (upperP ka)<=Z.of_N (bigToken s x))%Z /\ open_at ka j e /\
    full_at ka (j+2) (S e) /\ open_at ka (j+4) (S e) /\ full_at ka (j+6) (S (S e))).
 { destruct Range as [(J & _)|(F & A & (B & D & E & T))].
   - split;[exact (direct_token ka b u s x K ltac:(lia) C)|].
     split;[exact (proj1 (early_merge ka (b+8) e K ltac:(lia) ltac:(lia)))|].
     split;[apply merge_full,early_merge;lia|]. split;[|apply merge_full,early_merge;lia].
     exact (proj1 (early_merge ka (b+8+4) (S e) K ltac:(lia) ltac:(lia))).
   - assert (Fit:forall a,a<=j+6 -> lin3e78_old.fits ka (a+2)).
     { intros a I0. apply (list_fits o). unfold j,b,indexO,pairsO in *. lia. }
     split;[exact (carry_token ka b u s x ltac:(lia) A C)|].
     split;[exact (late_cross _ _ _ (Fit j ltac:(lia)) B)|].
     split;[exact (late_full _ _ _ (Fit (j+2) ltac:(lia)) D)|].
     split;[exact (late_cross _ _ _ (Fit (j+4) ltac:(lia)) E)|exact (late_full _ _ _ (Fit (j+6) (le_n _)) T)]. }
 destruct Plan as (A & Open & M1 & Next & M2).
 set (l:=leftFrom ka (b+16) (Lres m)).
 set (L:=residual ka (j+2) 2 (residual ka (j+4) 2 (residual ka (j+6) 2 l))).
 replace j with (b+6+2) in Open by (unfold j;lia).
 destruct (lower_room ka (b+6+2) e (bigToken s x) (upperP ka) K (open_exp _ _ _ Open) ltac:(unfold upperP,Pnx;lia) A) as (Fund & F).
 destruct (place_under ka (b+6) e (bigToken s x) L out K Open Fund) as (_ & _ & Move).
 replace (b+6+2) with j in F,Move by (unfold j;lia).
 assert (Z:S (S (sizeM ka))<=upperP ka)
  by (rewrite (proj1 (sizes_upper ka));unfold sizeM,PEof;lia).
 destruct (three_pairs ka j (S e) (lowerGap ka j e (bigToken s x)) l out (upperP ka) K M1 Next M2 Z F)
   as (_ & v & y & f & C' & _ & Run).
 eexists. split.
 - replace (leftFrom ka j) with (leftFrom ka (b+6+2)) by (f_equal;unfold j;lia).
   do 4 (rewrite left_pair by (exact K || (apply (list_fits false m);cbn [origin];lia))).
   replace (b+6+2) with j by (unfold j;lia).
   replace (j+2+2) with (j+4) by lia. replace (j+4+2) with (j+6) by lia. replace (j+6+2) with (b+16) by (unfold j;lia).
   exact (progress_trans _ _ _ _ Move Run).
 - split.
   + unfold b,indexO,cntA in Count. unfold pairsO,cntA.
     destruct o;cbn [origin] in *;lia.
   + split.
     * intros D. destruct Range as [(_ & T)|(_ & P)];[exact (let G:=date_gatesO o m Q T D in conj (proj1 G) (gates_full _ _ _ (proj2 G)))|exact P].
     * exists s,x,v,y,f. refine (conj C (conj C' _)). rewrite <-(index_line o Q). reflexivity.
Qed.
End lin3e610_place.

Module lin3h07_shift.
Import lin3e221_place lin3e137_cnt lin3r_rules lin3e20_zone lin3e223_place lin3e224_rear lin3e223_cycle lin3e227_relay lin3e368_origin lin3e96_ind
 lin3h05_origin lin3e526_path lin3e221_blocks lin3e221_cross lin3e610_place lin3e93_sweep lin3e451_pairs.
Local Open Scope nat_scope.
Lemma shift_pair o Q : firstIndex o (pairsO o Q)=nextEight (indexO o Q+8).
Proof. pose proof (index_line o Q) as E. unfold relayIndex in E. unfold nextEight. lia. Qed.
(* The first placement is independent of how many of the next
   crossings succeed. *)
Theorem shift_placeO o m Q s p out :
 let ka:=S m+2 in let k:=pairsO o Q in let b:=indexO o Q+8 in let u:=S (S (countO o Q)) in
 let j:=nextEight b in let d:=twoExtra u in
 2*fourMore k<=cntA m o ->
 gates ka b u -> enables ka j d -> carryData ka b u s p ->
 let w:=lowerGap ka j d (bigToken s p) in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\ exists mid,
 lin3e13_turn.ready (freeLeftO o m Q) ([S0]^^(N.to_nat (bigToken s p-2)) *> out) -[tm]->+ mid /\
 placed_slot m o (S k) (S d) w (Lres m) out mid.
Proof.
 intros ka k b u j d Count A En C w.
 assert (K:3<=ka) by (unfold ka;lia).
 pose proof (shift_pair o Q) as E. fold k b j in E.
 pose proof (carry_token ka b u s p ltac:(lia) A C) as U.
 pose proof (late_cross ka j d (list_fits o m (j+2) ltac:(unfold firstIndex,fourMore in *;lia)) En) as Test.
 assert (J:b+6+2=j) by (unfold j,nextEight;lia). rewrite <-J in Test.
 destruct (lower_room ka (b+6+2) d (bigToken s p) (upperP ka) K (lin3e227_place.open_exp _ _ _ Test) ltac:(unfold upperP,Pnx;lia) U) as (Fund & Bound).
 destruct (lin3e227_place.place_under ka (b+6) d (bigToken s p) (leftFrom ka (j+2) (Lres m)) out K Test Fund) as (_ & _ & Run). rewrite J in Bound,Run. fold w in Bound,Run.
 split;[exact Bound|]. eexists. split.
 - unfold freeLeftO. fold ka k. rewrite E,(left_pair ka j _ K (list_fits o m (S j) ltac:(unfold firstIndex,fourMore in *;lia))).
   exact Run.
 - unfold placed_slot,slot. rewrite index_next,Nat.add_sub,E. exact (conj (proj2 En) eq_refl).
Qed.
Definition budgetO (o:bool) m Q :=
 let ka:=S m+2 in
 2*pairsO o (S Q)<cntA m o /\
 fullGates ka (indexO o Q+8*2) (countO o Q+2*2).
Theorem shift_budgetO o m Q s x Rt z :
 let ka:=S m+2 in let b:=indexO o Q+8 in let u:=S (S (countO o Q)) in
 (4+Q<=ka \/ (budgetO o m Q /\ gates ka b u)) ->
 carryData ka b u s x ->
 exists dst, lin3e13_turn.ready (freeLeftO o m Q) ([S0]^^(N.to_nat (bigToken s x-2)) *> denZ (upperP ka) z Rt) -[tm]->+ dst /\
 freeAtO o m Rt (S Q) z dst.
Proof.
 intros ka b u Date C.
 destruct (next_date o Q) as (Ni & Nt).
 pose proof (shift_return_word o m (S Q) s x Rt z) as M. cbv zeta in M. rewrite Ni,Nt in M.
 unfold freeLeftO. rewrite <-(index_line o Q).
 replace (indexO o Q+16) with (b+8) by (unfold b;lia).
 refine (M _ C). destruct Date as [Early|((Count & B) & A)];[left;lia|right].
 replace (indexO o Q+8*2) with (b+8) in B by (unfold b;lia).
 replace (countO o Q+2*2) with (S (S u)) in B by (unfold u;lia).
 exact (conj Count (conj A B)).
Qed.
End lin3h07_shift.
