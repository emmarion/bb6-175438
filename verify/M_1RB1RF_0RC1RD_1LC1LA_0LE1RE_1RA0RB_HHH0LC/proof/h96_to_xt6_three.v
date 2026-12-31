(* 1 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e21_to_e196_balance e115_to_e211_gate e121_to_e202_path b2_to_s3_walk e137_to_e293_walk e20_to_xh4_ser e210_to_e690_price
 e221_to_e308_gate e227_to_e373_lift e235_to_x75_room e206_to_e618_low e37_to_e127_toti e445_to_i49_final e450_to_xw2_fold e702_to_xu6_ser
 e708_to_v21_tight e74_to_e96_ind e83_to_e105_model e89_to_e493_accept e89_to_e701_range xm9_to_xs8_wroute.
From L3 Require lin3e108_l1s lin3e35_kap lin3e705_end lin3e93_sweep lin3h94_tail lin3xt6_route.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xt6_three.
(* An opening crossing is refused behind an accepted merge. In either half
   the tape is then the same: the word that the merge left stands in the
   last gap of the trail, and behind that gap is nothing or one older word. *)
Import lin3b2_rle lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e368_origin lin3e83_law lin3e35_kap lin3e223_place lin3e92_inv lin3e92_crossz
 lin3e93_sweep lin3e220_choice lin3e221_full lin3e221_blocks lin3e223_cycle lin3e224_rear lin3h94_tail lin3e96_ind lin3xt6_core lin3xt6_route
 lin3xs8_wroute lin3e451_pairs.
(* What the last gap must hold. Only behind a paid merge may it lose an
   object, and there it has the room. *)
Definition openToken k i t g :=
 (L6K k<=g)%N /\ (Z.of_N g<=64*p4 (upperP k))%Z /\ lin3e105_skel.rN g=3 /\
 (mergeOK k i t -> (12*p4 (PK k)+64<=Z.of_N g)%Z).
(* The token that the last turn carried has it. *)
Lemma carried_open k i t s x : 3<=k -> fullGates k i t -> carryData k i t s x ->
 openToken k (i+6) (S (S t)) (bigToken s x-2)%N.
Proof.
 intros K F C. destruct (lin3xs8_full.token_room k i t s x K F C) as (Lo & Up & Rg).
 split;[exact Lo|]. split;[exact Up|]. split;[exact Rg|]. intro P.
 destruct (lin3e308_test.full_paid k i t K F) as (A & B). destruct F as (_ & _ & D & _).
 exact (lin3e704_size.big_gap k _ (carry_token k i t s x K (conj A (conj B (conj D P))) C)).
Qed.
(* The slot that a merge of the same turn returned has it too. *)
Lemma returned_open k i t : 3<=k -> enables k i t -> openToken k i t (N.of_nat (countM k i (2+t)+3)).
Proof.
 intros K E. destruct (lin3v04_gain.gain_res k i t K E) as (Rg & _ & Up). pose proof (lin3v04_gain.gain_big k i t K E) as Big.
 exact (conj (lin3e704_size.gap_pays k _ Big) (conj Up (conj Rg (fun _=>Big)))).
Qed.
Theorem opening_read {c} o m (RT:Route c o m) h t g old R Rr src :
 let k:=S m+2 in let u:=lin3e705_end.turnsLeftO o m h in let a:=firstIndex o h in let i:=a-2 in
 2*h+16<=cntA m o -> 1<=t -> enables k i t -> ~enables k a t ->
 openToken k i t g -> behind k g old R Rr ->
 (valOKh k i (t+1) -> (capK k<=tokJ k i (t+1))%Z -> TrL k a t g [] R (leftFrom k a (Lres m)) src) ->
 reaches c m (leavesAt c m (if old then exitW RT (u+2) (t-1) else exitW RT u t)) (den Rr) src.
Proof.
 intros k u a i N T En Bad (Lo & Up & Rg & Big) Back Enter. assert (K:3<=k) by (unfold k;lia).
 destruct (enable_down k i t (t+1) K En ltac:(lia)) as (V1 & Cap). pose proof (proj1 En) as V.
 assert (Facts:i+2=a /\ 2*t<=a+2 /\ expOK i (2+t) /\ valOKh k (i+2) (2+t)) by (unfold valOK,expOK,i in *;lia).
 destruct Facts as (Ei & Td & Ex & V2). rewrite <-Ei in Bad.
 pose proof (lin3f01_enter.cross_fail k i t K V2 Ex Bad) as Price.
 assert (High:~mergeOK k i t -> (4*2^pK k<=3840*Yq k i (2+t))%Z).
 { intro No. pose proof (lin3h96_stop.stop_price k i t K V No). lia. }
 destruct (lin3h94_pass.trail_pass o m (Lres m) h t g R src ltac:(lia) Ex Price Cap) as (lean & os & dst & Run & At & Gap & Full);[|exact (Enter V1 Cap)|].
 { destruct (lin3e115_entry.bandR k i (2+t)) eqn:B.
   - right. exact (lin3x75_room.refused_room k i t g K Ex Price (Big (conj En B))).
   - left. apply High. intros (_ & P). rewrite B in P. discriminate P. }
 exact (landed Run At (slot_read o m RT h t g lean old os R Rr N T Td Lo Up (fun _=>Rg) Gap Back)).
Qed.
End lin3xt6_three.
