(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c4_to_e30_gen d0_to_e18_cycle d18_to_d26_hand e112_to_e216_room e115_to_e211_gate e121_to_e202_path e12_to_e12_place
 e137_to_e293_walk e15_to_e17_bval e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e33_to_e509_amount e35_to_e702_origin e37_to_e127_toti
 e360_to_e496_extra e485_to_e493_digits lin3e509_window lin3e134_tok e83_to_e105_model e89_to_e493_accept e89_to_e701_range e9_to_e16_pi r2_to_r6_sym.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e221_cross.
Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3e13_turn lin3e35_kap lin3e212_merge lin3e92_crossz
 lin3e83_law lin3s3_ret lin3e92_inv lin3e20_asc lin3e9_unit lin3e9_inv lin3e221_blocks lin3e484_pre
 lin3e486_front lin3e494_follow lin3e448_cross lin3e486_align lin3e494_front lin3e221_full lin3e35_wok lin3e115_entry lin3e89_tokj.
Local Open Scope Z_scope. Local Open Scope nat_scope.
(* The largest token index controls the entire crossing. *)
Definition open_at ka i t :=
 fits_at ka i /\ lin3e509_window.window_at ka i (2+t) /\ (capK ka<=tokJ ka i (2+t))%Z.
Definition merge_at ka i t := open_at ka i t /\ bandR ka i (2+t)=true.
Lemma early_merge ka i t :
 4<=ka -> 2*(2+t)+2<=i<=12*ka -> 5*(2+t)<=2*i+1 -> merge_at ka i t.
Proof.
 intros K I J. destruct (lin3e480_prices.linear_price ka i (2+t) K ltac:(lia) (proj2 I)
   ltac:(unfold lin3e134_tok.expZ;lia)) as (C & B).
 exact (conj (conj (fits_strip _ _ K (proj2 I)) (conj (or_intror (conj (proj1 I) J)) C)) B).
Qed.
Lemma late_cross ka i t : fits_at ka i -> enables ka i t -> open_at ka i t.
Proof. intros F (V & C). exact (conj F (conj (or_introl V) C)). Qed.
Lemma late_merge ka i t : fits_at ka i -> mergeOK ka i t -> merge_at ka i t.
Proof. intros F (E & B). exact (conj (late_cross _ _ _ F E) B). Qed.
Theorem cross_hidden ka i t l G r Ke W0 r0 :
 4<=ka -> open_at ka (i+2) t ->
 Forall (le 2) Ke -> lin3w_wipe.startsPO' W0=true ->
 rs (tl0 (lin3w_episodes.fw Ke W0)) r0=[S0]^^(N.to_nat G) *> r -> (4096<=G)%N ->
 arrival_data ka (i+2) t /\
 lin3w_wipe.CHr (two_in ka i l) (Ke++btoks (blocks ka i t)) W0 r0 -[tm]->+
 arrival ka (i+2) t l G r.
Proof.
 intros K (F & V & C) HK HW R B.
 assert (I:2*(2+t)<=i+2) by (unfold lin3e509_window.window_at,valOK,hK in V;destruct (Nat.odd ka);lia).
 pose proof (amount_full ka i K ltac:(unfold fits_at in *;lia)) as A.
 apply follow_blocks;[lia|exact I|exact A| |exact B| |exact HK|exact HW|exact R].
 - intros j H.
   assert (B0:(capK ka<=tokJ ka (i+2) j)%Z).
   { pose proof (tokJ_anti ka (i+2) j (2+t) ltac:(lia) ltac:(lia) ltac:(lia)). lia. }
   split;[exact B0|]. split;[apply rem_nonneg;[lia|lia|unfold expOK;lia]|].
   refine (proj1 (lin3e509_window.lower_window ka (i+2) j ltac:(lia) (proj1 H) _ B0)).
   unfold lin3e509_window.window_at,valOK in V |- *. lia.
 - intros v. apply wipe_at;[exact K|exact F|apply pay_first;lia].
Qed.
Theorem cross_walk ka i t l G r :
 4<=ka -> open_at ka (i+2) t -> (4096<=G)%N ->
 arrival_data ka (i+2) t /\
 walkS (two_in ka i l) (blocks ka i t) (G+2) r -[tm]->+ arrival ka (i+2) t l G r.
Proof.
 intros K E B. rewrite (walkS_chr _ _ (G+2) _ (N.to_nat G) ltac:(lia)).
 exact (cross_hidden ka i t l G r [] (repeat Tp (S (N.to_nat G))) r K E
   (Forall_nil _) eq_refl (rs_tl0_rep _ _) B).
Qed.
End lin3e221_cross.

Module lin3e227_place.
Import lin3e35_cst lin3e93_sweep lin3e223_place lin3e223_token lin3r_rules lin3r_round lin3k_phi lin3e35_kap lin3e17_val lin3e89_climb
 lin3e83_law lin3e92_inv lin3e9_inv lin3e9_unit lin3e212_merge lin3s3_ret lin3e486_front lin3e494_front lin3e221_cross lin3e221_place lin3e448_cross.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma open_exp ka i t : open_at ka i t -> expOK i (2+t).
Proof. intros (_ & I & _). unfold lin3e509_window.window_at,lin3e92_crossz.valOK in I. unfold expOK. lia. Qed.
Theorem place_under ka a t X l r Ke W0 r0 :
 4<=ka -> open_at ka (a+2) t ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z -> Forall (le 2) Ke -> lin3w_wipe.startsPO' W0=true ->
 rs (tl0 (lin3w_episodes.fw Ke W0)) r0=[S0]^^(N.to_nat (X-2)) *> r ->
 let i:=a+2 in let w:=lowerGap ka i t X in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 lin3w_wipe.CHr (two_in ka a l) (Ke++btoks (stripe ka a t)) W0 r0 -[tm]->+
 placed ka i (S t) l w r.
Proof.
 intros H O A Hk Hw Hr i w. pose proof (open_exp _ _ _ O) as I.
 destruct (lower_room ka i t X ltac:(lia) I A) as (X0 & W & V). fold w in W,V.
 destruct (cross_hidden ka a t l (X-2) r Ke W0 r0 H O Hk Hw Hr ltac:(lia)) as (D & P).
 split;[exact W|].
 exact (progress_trans _ _ _ _ P (place_reading ka i t l (X-2) r w ltac:(lia) I ltac:(lia)
   D ltac:(clear - V X0;lia))).
Qed.
Theorem placement ka a t m l r :
 4<=ka -> open_at ka (a+2) t -> sufficient ka m ->
 let i:=a+2 in let w:=gapAfter ka i t m in
 4100<=w /\ returned ka a t (two_in ka a l) m r -[tm]->+ placed ka i (S t) l w r.
Proof.
 intros H O M i w. pose proof (open_exp _ _ _ O) as I.
 assert (B:(4096<=N.of_nat (m+3))%N) by (unfold sufficient in M;lia).
 destruct (cross_walk ka a t l (N.of_nat (m+3)) r H O B) as (D & Run).
 destruct (can_place ka i t m M (proj1 D)) as (W & V). fold w in W,V.
 split;[exact W|]. replace (N.of_nat (m+3)+2)%N with (N.of_nat (5+m)) in Run by lia.
 exact (progress_trans _ _ _ _ Run (place_reading ka i t l _ r w ltac:(lia) I B D
   (return_price ka i t m w ltac:(lia) I V))).
Qed.
End lin3e227_place.

Module lin3e368_carry.
Import lin3r_rules lin3k_phi lin3b1_jump lin3e35_kap lin3e212_merge lin3e35_size lin3e220_merge
 lin3e494_front lin3e486_front lin3e221_full lin3e221_cross lin3e448_cross.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma arrive_placed ka a t w l r :
 4<=ka -> open_at ka (a+2) t ->
 let i:=a+2 in arrival_data ka i t /\
 placed ka a t (two_in ka a l) w r -[tm]->+ before_merge ka i t w l r.
Proof.
 intros K E i. pose proof (hl_K ka ltac:(lia)) as L.
 destruct (cross_walk ka a t l (6*LpN (PK ka)) (trainS (PK ka) (N.of_nat w) r)
   K E ltac:(clear - L;lia)) as (Data & P).
 replace (6*LpN (PK ka)+2)%N with (N.of_nat (6*Lp (PK ka)+2)) in P by (rewrite LpN_eq;lia).
 exact (conj Data P).
Qed.
Theorem merge_placed ka a t w l r :
 4<=ka -> merge_at ka (a+2) t -> 4100<=w ->
 let i:=a+2 in let j:=2+t in
 exists rho m, paidM ka i j rho m /\
 placed ka a t (two_in ka a l) w r -[tm]->+ mergedM ka l (stripe ka i t) w r rho m.
Proof.
 intros K (E & B) W i j.
 destruct (arrive_placed ka a t w l r K E) as ((Y & S1 & U & D) & P).
 destruct E as (_ & V & C).
 destruct (lin3e509_window.lower_window ka i j ltac:(lia) ltac:(unfold j;lia) V C) as (_ & h & Win).
 destruct (merge_any ka i j h _ l (stripe ka i t) w r _ _ ltac:(lia) ltac:(unfold j;lia)
   eq_refl Win (band_wide _ _ _ B) W Y S1 U D) as (rho & m & M & Run).
 exists rho,m. exact (conj M (progress_trans _ _ _ _ P Run)).
Qed.
End lin3e368_carry.

Module lin3e368_origin.
Import lin3e36_res lin3e212_short lin3e115_entry lin3e16_res lin3e78_old lin3e137_cnt lin3e221_place lin3e221_loop
 lin3e92_crossz lin3e83_law lin3e486_front lin3e486_align lin3e36_resK lin3e223_cycle.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition origin (irr:bool) := if irr then 1 else 0.
Definition firstIndex (irr:bool) k := 2*k+origin irr.
Definition pairBase ka irr k := firstIndex irr k-2-i0K ka.
Definition restAt ka irr N k l :=
 resN l (map (lin3e78_old.chk ka) (seq (firstIndex irr k) (N-2*k))).
(* Both kinds of stop expose a gap g and the same last token.
   A placed train is part of the suffix. *)
Import lin3e212_merge lin3e221_blocks lin3e35_kap lin3k_phi.
Definition slot n irr k t g l r c :=
 let ka:=level n in let i:=firstIndex irr k-2 in
 (capK ka<=tokJ ka i (1+t))%Z /\
 c=walkS (restAt ka irr (cntA (S n) irr) k l) (blocks ka i t) (N.of_nat (g+2)) r.
Definition placed_slot n irr k t w l r :=
 let p:=PK (level n) in
 slot n irr k t (6*Lp p) l (trainS p (N.of_nat w) r).
Lemma slot_index irr k : firstIndex irr (S k)-2=firstIndex irr k.
Proof. unfold firstIndex. lia. Qed.
Lemma split_at ka irr N k i l : i+2=firstIndex irr k -> 2*S k<=N ->
 restAt ka irr N k l=two_in ka i (restAt ka irr N (S k) l).
Proof.
 intros I H. unfold restAt,two_in. rewrite I.
 replace (N-2*k) with (S (S (N-2*S k))) by lia.
 replace (firstIndex irr (S k)) with (S (S (firstIndex irr k))) by (unfold firstIndex;lia).
 reflexivity.
Qed.
Lemma split_cycle ka irr N k l :
 let i:=firstIndex irr k in let L h:=restAt ka irr N h l in
 2*fourMore k<=N ->
 L (S k)=two_in ka i (L (S (S k))) /\
 L (S (S k))=two_in ka (i+2) (L (S (S (S k)))) /\
 L (S (S (S k)))=two_in ka (i+4) (L (fourMore k)).
Proof.
 intros i L H. unfold fourMore in *. repeat split;apply split_at;unfold i,firstIndex;lia.
Qed.
Lemma fits_cycle ka irr k nn : fitsK ka nn -> pairBase ka irr k+10<=nn ->
 forall a,a<=firstIndex irr k+6 -> fits_at ka a.
Proof. unfold fitsK,pairBase,fits_at. lia. Qed.
Definition relayIndex irr k i := i+16=firstIndex irr k.
End lin3e368_origin.

Module lin3e228_loop.
Import lin3r_rules lin3e36_res lin3e36_resK lin3e92_inv lin3e35_wok lin3e221_full lin3e221_next lin3e224_class lin3e228_capacity lin3e224_margin.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition window ka i t j :=
 largeExp ka i t /\ 2<=j /\ margin ka (i+8*j) (t+2*j).
Lemma window_checks ka i t j : 3<=ka -> window ka i t j ->
 forall a, a<=j -> checkAt ka (i+8*a) (t+2*a).
Proof.
 intros K (E & J & B) a A.
 set (u:=i+8*a). set (v:=t+2*a).
 assert (D:largeExp ka u v) by (unfold largeExp,u,v in *;lia).
 assert (M:margin ka u v) by (unfold margin,smallIndex,u,v in *;lia).
 split;[|exact (conj M D)].
 assert (T:forall x y, 4*u+8*y<=4*x+8*v -> x<=u+6 -> y<=v+2 -> mergeOK ka x y).
 { intros x y L X Y. apply regular_index;[exact K| |].
   - unfold valOKh,hK. unfold largeExp in D. destruct (Nat.odd ka);lia.
   - unfold smallIndex. unfold margin,smallIndex in M. lia. }
 split;[apply T;lia|]. split;[apply T;lia|].
 split;[exact (proj1 (T (u+4) (S v) ltac:(lia) ltac:(lia) ltac:(lia)))|apply T;lia].
Qed.
End lin3e228_loop.

Module lin3e369_cycle.
Import lin3r_rules lin3e35_kap lin3e212_merge lin3e213_pair lin3e213_train lin3e220_choice lin3e220_merge
 lin3e221_blocks lin3e221_place lin3e221_full lin3e221_cross lin3e227_place lin3e222_guard lin3e222_child
 lin3e222_pair lin3e222_five lin3e368_carry lin3e93_sweep lin3e494_front lin3e486_front lin3e20_zone lin3e216_room lin3e38_cyc.
Local Open Scope Z_scope. Local Open Scope nat_scope.
(* The overflow exposes the returned tape even if the next crossing
   fails. If it succeeds, the next placement keeps exactly that rear. *)
Theorem through_slots ka i t W l r z :
 4<=ka -> merge_at ka (i+2) t ->
 S (S (sizeM ka))<=z -> (2*p4 z<=Z.of_nat W)%Z ->
 let g:=residueM ka (i+2) (2+t) W in let m:=countM ka (i+2) (2+t) in
 let w:=gapAfter ka (i+4) t m in let R:=olderGap ka g r in
 let L:=two_in ka (i+2) l in let src:=placed ka i t (two_in ka i L) W r in
 (ccUK ka<=Z.of_nat g /\ p4 z<=2*Z.of_nat (afterChild ka g))%Z /\
 sufficient ka m /\ src -[tm]->+ returned ka (i+2) t L m R /\
 (open_at ka (i+4) t -> 4100<=w /\ src -[tm]->+ placed ka (i+4) (S t) l w R).
Proof.
 intros H E U V g m w R L src. assert (K:3<=ka) by lia.
 pose proof (compare_p4 6 z ltac:(unfold sizeM,PEof,PK in U;clear - U;lia)) as A.
 change (4096<=p4 z)%Z in A.
 destruct (ample_guard ka (i+2) t W z K (proj2 E) ltac:(lia) V) as (O & B).
 destruct (merge_placed ka i t W L r H E ltac:(lia)) as (rho & b & M & P).
 pose proof (overflow_merge ka (i+2) (2+t) rho b W L (stripe ka (i+2) t) r M ltac:(lia) O) as Q.
 pose proof (progress_trans _ _ _ _ P Q) as Run.
 pose proof (carry_funds ka (i+2) (2+t) K
   (rem_nonneg ka (i+2) (2+t) K ltac:(lia) (open_exp _ _ _ (proj1 E)))) as F.
 split;[exact (pay_bound ka z g K U B)|]. split;[exact F|]. split;[exact Run|]. intro T.
 replace (i+4) with (i+2+2) in T by lia.
 destruct (placement ka (i+2) t m l R H T F) as (D & Step).
 replace (i+2+2) with (i+4) in D,Step by lia.
 exact (conj D (progress_trans _ _ _ _ Run Step)).
Qed.
(* The opening t=0 and the later visits traverse the same three pairs. *)
Theorem three_pairs ka i t W l r z :
 4<=ka -> merge_at ka (i+2) t -> open_at ka (i+4) t -> merge_at ka (i+6) (S t) ->
 S (S (sizeM ka))<=z -> (2*p4 z<=Z.of_nat W)%Z ->
 let g:=residueM ka (i+2) (2+t) W in let w:=gapAfter ka (i+4) t (countM ka (i+2) (2+t)) in
 let L:=two_in ka i (two_in ka (i+2) (two_in ka (i+4) l)) in
 (4100<=w /\ Z.of_nat w=cycleGap ka i (1+t)) /\
 (ccUK ka<=Z.of_nat g /\ p4 z<=2*Z.of_nat (afterChild ka g))%Z /\
 exists rho m, paidM ka (i+6) (2+S t) rho m /\
 placed ka i t L W r -[tm]->+
 mergedM ka l (stripe ka (i+6) (S t)) w (olderGap ka g r) rho m.
Proof.
 intros H B C D U V g w L.
 destruct (through_slots ka i t W (two_in ka (i+4) l) r z H B U V) as (Bound & _ & _ & Next).
 destruct (Next C) as (A & P). fold w in A,P.
 replace (i+6) with (i+4+2) in D by lia.
 destruct (merge_placed ka (i+4) (S t) w l (olderGap ka g r) H D A) as (rho & m & M & Q).
 replace (i+4+2) with (i+6) in M,Q by lia.
 split;[exact (conj A (cycle_exact_at ka i t ltac:(lia) (open_exp _ _ _ (proj1 B))))|].
 split;[exact Bound|]. exists rho,m. exact (conj M (progress_trans _ _ _ _ P Q)).
Qed.
End lin3e369_cycle.

Module lin3e369_depth.
Import lin3r_rules lin3e228_loop lin3e224_margin lin3e221_next lin3e83_law lin3e36_res lin3e36_resK lin3e35_kap lin3e368_origin.
Local Open Scope nat_scope.
Lemma window_both ka irr k i t j :
 i0K ka+4<=firstIndex irr k -> relayIndex irr k i ->
 window ka i t j -> fitsK ka (pairBase ka irr k+10).
Proof.
 intros I H (_ & J & B). unfold fitsK,pairBase,PbK.
 unfold relayIndex in H. unfold margin,smallIndex,pK in B. lia.
Qed.
End lin3e369_depth.

Module lin3e373_lift.
Import lin3c3_marker lin3d27_death lin3e9_inv lin3e227_relay lin3e223_cycle lin3e223_place lin3e221_loop lin3e137_cnt lin3e368_origin
 lin3e221_blocks lin3e20_asc lin3e13_turn lin3e9_ret lin3e36_resK lin3e36_res lin3e224_rear lin3r_round lin3r_rules.
Local Open Scope nat_scope.
Lemma token_front v Bs l r :
 lin3w_wipe.CHr (ls l (btoks (N.of_nat v::Bs))) [] [Tp] r=lin3w_wipe.CHr (ls l (btoks Bs)) [2;v] [Tp] r /\
 gapsR (N.of_nat v::Bs) (rs (tl0 [Tp]) r)=gapsR Bs ([S0]^^(v-2) *> mk6 *> r).
Proof.
 unfold lin3w_wipe.CHr. cbn [btoks flat_map app gapsR tl0 rs]. rewrite Nat2N.id.
 replace (N.to_nat (N.of_nat v-2)) with (v-2) by lia. split;reflexivity.
Qed.
End lin3e373_lift.
