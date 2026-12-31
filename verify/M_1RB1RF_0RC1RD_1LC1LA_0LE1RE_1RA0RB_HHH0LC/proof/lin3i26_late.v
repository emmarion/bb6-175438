From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e121_to_e202_path e74_to_e96_ind e21_to_e196_balance ex6_to_ex6_wave d0_to_e18_cycle e112_to_e216_room e206_to_e618_low
 e210_to_e690_price e221_to_e308_gate e360_to_e496_extra e197_to_e356_size e225_to_e226_exit e227_to_e373_lift e488_to_e607_rise e494_to_h10_route
 e89_to_e701_range b2_to_s3_walk e22_to_e57_ev e33_to_e509_amount e53_to_e231_rear d18_to_d26_hand e108_to_xv8_fall e311_to_e525_entry
 e235_to_x75_room e306_to_e534_residue e407_to_e490_ten e89_to_e493_accept.
From L3 Require lin3e221_loop lin3e93_sweep lin3r_round lin3r_rules.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Import lin3e221_place Individual62 lin3b1_jump lin3b2_rle lin3e20_zone lin3e212_merge lin3e213_contact lin3e213_pair lin3e216_room lin3e221_blocks
 lin3e221_loop lin3e222_child lin3e223_lower lin3e223_place lin3e224_cross lin3e225_gap lin3e225_short lin3e227_relay lin3e227_start lin3e230_enter
 lin3e368_origin lin3e494_cycle lin3e494_front lin3e497_balance lin3e498_band lin3e499_contact lin3e526_join lin3e529_install lin3e610_place
 lin3e92_inv lin3e93_sweep lin3e9_inv lin3e9_ret lin3h05_origin lin3k_phi lin3r_round lin3r_rules lin3d25_train lin3d28_dd lin3e451_pairs lin3e96_ind.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4.

(* The balance of the opening is the value of the root at its date 0. *)
Lemma window_zero o ka : 3<=ka -> exists h,lin3e108_end.window (upperP ka) h (atDateO o ka 0 mod mZ h).
Proof.
 intro K. unfold atDateO,indexO,countO. rewrite !Nat.add_0_r.
 exact (lin3ex6_wave.carried_window ka 0 _ _ K (Nat.le_0_l _) (lin3ex6_wave.carried_first o ka K) eq_refl).
Qed.
(* A bare rear in front of the root: the register merges with it at once and stands at the word behind. *)
Lemma bare_leads ka d y rear Rt h : let q:=qHigh ka in let D:=upperDebt ka d y in
 3<=ka -> (4^Z.of_nat (upperP ka)<=Z.of_nat y)%Z -> highBand ka d -> lin3e108_end.window (upperP ka) h (d mod mZ h) -> den Rt 0inf=nextRear ka y rear ->
 leads (upperP ka) d [] Rt (fun l c=>holding (KE,[],q,value q D) (upperMass ka d y) l rear c) (fun v=>zStart ka (v+2)).
Proof.
 intros q D K Y A HW E s n G l Small R.
 destruct (high_cross ka h _ s n G K Small ltac:(rewrite R;exact (proj1 A)) ltac:(rewrite R;exact (proj1 (proj2 A))) ltac:(rewrite R;reflexivity) HW)
   as (s1 & n1 & Ge & rho & m & c & (T & _ & X) & (_ & Fit & M) & J & P & N).
 rewrite R in P,N.
 specialize (X l (train Long (upperP ka) y rear)).
 pose proof (M (N.of_nat y) (ls l (btoks [bigToken s n])) rear ltac:(lia)) as Run. rewrite Nat2N.id in Run.
 assert (B:N.to_nat (bigSix ka)=6*Lp (upperP ka)) by (unfold bigSix;rewrite LpN_eq;lia).
 cbn [trailR] in X. rewrite B in X.
 eexists. exists [bigToken s n]. split;[|split;[exact T|split]].
 - unfold upAt. change (denZ (upperP ka) [] Rt) with (den Rt 0inf). rewrite E. exact (evstep_trans _ _ _ _ X Run).
 - replace (N.to_nat (N.of_nat y-c)) with (y-N.to_nat c) by lia. unfold q. rewrite high_eq in J |- *.
   exact (lin3e220_merge.paid_register (upperP ka) d rho m c y (ls l (btoks [bigToken s n])) rear ltac:(lia) J P N).
 - intros v R'. change (denZ (upperP ka) (zStart ka (v+2)) R') with ([S1]^^6 *> [S0]^^(N.to_nat (N.of_nat (v+2-2))) *> den R' 0inf).
   replace (N.to_nat (N.of_nat (v+2-2))) with v by lia. cbn [gapsR]. rewrite N2Nat.inj_sub. reflexivity.
Qed.
(* The first stripe of the root closes at row 12 on a regular level, where the stripe already has one pair, or at row 9
   on a line, where it has none. A gap X in front of the rear r pays for it. *)
Lemma first_stripe o m X z r : let ka:=S m+2 in let a:=12-3*origin o in let t:=1-origin o in let W:=lowerGap ka a t X in
 upperP ka+5<=z -> (3*p4 z<=Z.of_N X)%Z ->
 (2*p4 z<=Z.of_nat W<=Z.of_N X)%Z /\
 lin3e13_turn.ready (ls (leftFrom ka a (Lres m)) (btoks (stripe ka (a-2) t))) ([S0]^^(N.to_nat (X-2)) *> r) -[tm]->+ placed ka a (S t) (leftFrom ka (a+2) (Lres m)) W r.
Proof.
 intros ka a t W Z0 Amount. assert (K:3<=ka) by (unfold ka;lia).
 assert (O:lin3e221_cross.open_at ka (a-2+2) t) by (apply lin3e221_cross.early_merge;unfold a,t;destruct o;cbn [origin];lia).
 assert (A:a-2+2=a) by (unfold a;destruct o;reflexivity).
 destruct (lin3e221_place.lower_room ka a t X z K ltac:(rewrite <-A;exact (lin3e227_place.open_exp _ _ _ O)) ltac:(unfold upperP,lin3e20_zone.Pnx in Z0;lia) Amount) as (Fund & Low).
 destruct (lin3e227_place.place_under ka (a-2) t X (leftFrom ka (a+2) (Lres m)) r K O Fund) as (_ & High & Run).
 rewrite A in High,Run. split;[exact (conj Low High)|].
 rewrite (left_pair ka a _ K) by (apply lin3e78_old.early_fits;unfold a;lia). exact Run.
Qed.
(* From the first stripe the root comes to its date 0 with nothing but the rear in front. *)
Lemma date_zero o m W z rear : let ka:=S m+2 in let i:=12-3*origin o in let t:=1-origin o in
 upperP ka+5<=z -> (2*p4 z<=Z.of_nat W)%Z -> lin3e25_body.Fin rear ->
 exists y Rt dst, (p4 z<=3*Z.of_nat y)%Z /\ y<=W /\ den Rt 0inf=nextRear ka y rear /\
 placed ka i (S t) (leftFrom ka (i+2) (Lres m)) W rear -[tm]->+ dst /\ freeAtO o m Rt 0 [] dst.
Proof.
 intros ka i t Z0 Wlo Fr. assert (K:3<=ka) by (unfold ka;lia). assert (A:origin o<=1) by (destruct o;cbn;lia).
 assert (Z1:S (S (sizeM ka))<=z) by (unfold upperP,lin3e20_zone.Pnx in Z0;unfold sizeM,lin3e20_zone.PEof;clear - Z0;lia).
 destruct (early_cycle ka i (S t) W (leftFrom ka (i+8) (Lres m)) rear z K ltac:(unfold i,t;lia) ltac:(unfold i;lia) ltac:(unfold i,t;lia) Z1 Wlo)
   as (_ & s & x & e & C & B & Go).
 set (g:=lin3e220_choice.residueM ka (i+2) (2+S t) W) in *.
 destruct (place_upper ka (leftFrom ka (i+8) (Lres m)) (stripe ka (i+6) (S (S t))) s x g e rear z K (proj1 C) Z0 B) as (Y & Up & Q).
 set (y:=gapUpper (upperP ka) s (afterChild ka g e)) in *.
 assert (F:exists Rt,den Rt 0inf=nextRear ka y rear).
 { destruct (lin3e25_body.Fin_train Long (S (upperP ka)) y _ Fr) as (Rt & E).
   exists Rt. symmetry. exact E. }
 destruct F as (Rt & E).
 assert (I:indexO o 0=i /\ countO o 0=t) by (unfold indexO,countO,i,t;lia). destruct I as (I & J).
 destruct (shift_return_word o m 0 s x Rt [] (or_introl K) ltac:(rewrite I,J;exact (ex_intro _ e C))) as (dst & Rise & Free).
 exists y,Rt,dst. split;[exact Y|]. split.
 - pose proof (shrink_upper ka s g e K (proj1 C)) as S1. pose proof (rem_nonneg ka (i+2) (S (2+t)) K ltac:(unfold expOK,i,t;lia)) as R0.
     pose proof (shrink_merge ka (i+2) (S (2+t)) W K R0) as S2. change (g<=W) in S2. change (y<=g) in S1. lia.
 - split;[exact E|]. split;[|exact Free].
   change (denZ (upperP (S m+2)) [] Rt) with (den Rt 0inf) in Rise. rewrite E,I,J in Rise.
   do 3 (rewrite left_pair by (exact K || (apply lin3e78_old.early_fits;unfold i;lia))).
   replace (i+2+2+2+2) with (i+8) by lia. replace (i+2+2) with (i+4) by lia. replace (i+4+2) with (i+6) by lia.
   refine (progress_trans _ _ _ _ Go (progress_trans _ _ _ _ Q _)).
   unfold upperWalk. rewrite (walkS_chr _ _ (N.of_nat (6*Lp (upperP ka)+2)) _ (6*Lp (upperP ka)) ltac:(lia)),lin3e13_turn.ready_zeros.
   refine (evstep_progress_trans _ _ _ _ (lin3e13_turn.walk_labels [bigToken s x] _ _ _) Rise).
   constructor;[|constructor]. pose proof (direct_token ka i t s x K ltac:(unfold i,t;lia) (ex_intro _ e C)) as T. pose proof (four_pos (upperP ka)). lia.
Qed.
(* The end of every opening, from the gap X in which the first stripe of the root closes. It is the visit of the root at its date 0. The register meets the rear like that
   of a loose row at any later contact, and what it pays starts the ascents at date one. *)
Theorem late_opening o n X z h i top g Rear :
 let ka:=level n in let a:=12-3*origin o in let t:=1-origin o in let e:=lin3e521_scale.dbHeight (upperP ka) h in
 4+origin o<=ka -> upperP ka+5<=z -> z+5<=qHigh ka -> (3*p4 z<=Z.of_N X<=120*p4 z)%Z ->
 lin3h13_start.contacts Rear -> lin3e521_scale.spacing (upperP ka) h -> e+3<=i ->
 lin3e25_body.Fin (Rear false h g) -> g<=top -> lin3e532_budget.creditAt i h g ->
 exists dst,lin3e13_turn.ready (ls (leftFrom ka a (Lres (S n))) (btoks (stripe ka (a-2) t))) ([S0]^^(N.to_nat (X-2)) *> Rear false h g) -[tm]->+ dst /\ lin3h13_start.registerAt o n e i top Rear dst.
Proof.
 intros ka a t e K Z0 Z5 (Xlo & Xhi) [_ Touch] Size Cap Fr Top Money. assert (K3:3<=ka) by lia.
 destruct (first_stripe o (S n) X z (Rear false h g) Z0 Xlo) as ((Wlo & Whi) & Open). set (W:=lowerGap _ _ _ X) in *.
 destruct (date_zero o (S n) W z _ Z0 Wlo Fr) as (y & Rt & c & Y & Yw & E & Run & Free).
 assert (I:indexO o 0=a /\ countO o 0=t) by (unfold indexO,countO,a,t;lia). destruct I as (I & J).
 assert (Bd:highBand ka (atDateO o ka 0)).
 { unfold atDateO,balanceAt. rewrite I,J. apply early_band;[lia|unfold expOK,a,t;destruct o;cbn [origin];lia|unfold a;lia]. }
 destruct (window_zero o ka K3) as (w & HW).
 assert (Y4:(4^Z.of_nat (upperP ka)<=Z.of_nat y)%Z /\ 4<=y).
 { pose proof (compare_p4 (5+upperP ka) z ltac:(clear - Z0;lia)) as Q. rewrite p4plus in Q. change (p4 5) with 1024%Z in Q. rewrite <-p4_eq. pose proof (four_pos (upperP ka)). clear - Y Q H. lia. }
 destruct Y4 as [Y4 Y5].
 pose proof (bare_leads ka _ y _ Rt w ltac:(lia) Y4 Bd HW E) as Lead.
 destruct (lin3e532_budget.spend i h e g ltac:(unfold e,lin3e521_scale.dbHeight,lin3e371_end.endHeight;lia) Cap Money) as [Funds Next].
 destruct (visit_exit o (S n) 0 [] Rt c _ _ (fun R v=>lin3h13_start.pricedAt e v /\ lin3e602_drive.kept i top Rear true e R)
   (lin3e548_count.room_bound o (S n) 0 ltac:(pose proof (lin3e92_crossz.pK_big ka);change (S (S n)+2) with ka;lia)) Lead Free) as (R & v & dst & (Pay & Kept) & Move & End).
 - intros l src Held. pose proof (compare_p4 z (qHigh ka) ltac:(lia)) as Zq.
   destruct (Touch (upperP ka) h g l src Size Funds) as (v & f & dst & Pay & (Low & High) & (T & Store) & Go & Out).
   { rewrite <-high_eq. exists (upperDebt ka (atDateO o ka 0) y),(upperMass ka (atDateO o ka 0) y).
     split;[split;[exact (short_band ka z _ y ltac:(lia) Z5 Bd Y5 ltac:(lia))|exact (lin3e500_price.incoming_band ka _ y K3 Bd ltac:(lia))]|exact Held]. }
   fold e in Pay,Low,Out,Store. exists T,v,dst. rewrite <-Store. split;[|exact (conj Go Out)].
   split;[exact Pay|]. exists f. split;[lia|exact (conj (Next f Low) Store)].
 - exists dst. split;[exact (progress_trans _ _ _ _ Open (progress_trans _ _ _ _ Run Move))|]. exists v,R. exact (conj Pay (conj Kept End)).
Qed.
