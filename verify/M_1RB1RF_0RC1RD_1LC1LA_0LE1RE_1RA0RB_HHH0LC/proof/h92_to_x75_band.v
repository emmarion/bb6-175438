(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 d0_to_e12_ret e110_to_h08_path e115_to_e362_gate e17_to_f74_low e184_to_e227_upper e20_to_ex5_tie
 e222_to_e364_carry e227_to_e335_child e227_to_e610_mature e232_to_e493_land e246_to_h10_exit e246_to_h81_walk e252_to_e391_range e259_to_i38_budget
 e308_factor_to_test e313_to_e593_input e318_to_e675_turn e33_to_e115_p10 e36_to_e78_old e448_to_f23_slots e477_to_f03_head e499_to_e512_hit
 e544_to_h24_row e610_to_h07_all e639_to_h12_origin e648_to_x93_return e674_to_i47_put e697_to_h22_four e703_balance_to_balance e74_to_e196_spill
 e79_to_e455_front e83_to_e89_tokj e84_to_zq_form e89_to_e701_range e92_to_e509_factor.
From L3 Require lin3h94_tail lin3v09_head.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3h92_shift.
Import Individual62 lin3e36_resK lin3e137_cnt lin3r_rules lin3e20_asc lin3e20_zone lin3e221_loop lin3e223_place lin3e224_rear lin3e9_inv lin3e9_ret
 lin3r_round lin3w_wipe lin3e223_cycle lin3e227_relay lin3e368_origin lin3e36_res lin3e96_ind lin3e610_mature lin3h05_origin lin3h07_shift.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition budgetO (o:bool) n Q :=
 let ka:=level n in
 2*pairsO o (S Q)<=cntA (S n) o /\
 fitsK ka (pairBase ka o (pairsO o Q)+10) /\
 gates ka (indexO o Q+8*2) (countO o Q+2*2).
Theorem shift_budgetO o n Fb Q s m Bs ts r Rt z :
 let ka:=level n in let b:=indexO o Q+8 in let u:=S (S (countO o Q)) in
 first_dateO o ka<=Q ->
 budgetO o n Q -> gates ka b u -> carryData ka b u s m -> ge2 Bs -> lin3w_wipe.startsPO' ts=true ->
 gapsR Bs (rs (tl0 ts) r)=[S0]^^(N.to_nat (bigToken s m-2)) *>
 denZ (upperP ka) z Rt ->
 exists dst,
 lin3w_wipe.CHr (ls (freeLeftO o n Fb Q) (btoks Bs)) [] ts r -[tm]->+ dst /\
 freeAtO o n Fb Rt (S Q) z dst.
Proof.
 intros ka b u L D A C G V Gap.
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct D as (Count & F & B).
 destruct (next_date o Q) as (Nk & Ni & Nt).
 pose proof (index_line o Q) as Id.
 pose proof (on_line o Q) as Ln.
 set (i:=indexO o Q) in *. set (t:=countO o Q) in *. set (k:=pairsO o Q) in *.
 assert (H:i0K ka+4<=firstIndex o k).
 { apply correct_dateO in L. unfold firstIndex,k,pairsO,i0K.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 replace (i+8*2) with (nextEight b) in B by (unfold nextEight,b;lia).
 replace (t+2*2) with (twoExtra u) in B by (unfold twoExtra,u;lia).
 unfold freeLeftO. fold ka i t k.
 rewrite (proj2 (Nat.ltb_ge _ _) L).
 assert (L1:first_dateO o (level n)<=S Q) by (fold ka;lia).
 replace (S (S (S (S t)))) with (twoExtra u) by (unfold u,twoExtra;lia).
 replace (i+8+6) with (b+6) by (unfold b;lia).
 rewrite Nk in Count.
 destruct (lift_saved_word n o k _ b u (Lres (S n) Fb) r s m ts Bs _
   H ltac:(unfold relayIndex in Id;unfold b;lia) Count F (le_n _) A B C V G Gap) as (dst & Run & Rel).
 exists dst. split;[exact Run|].
 rewrite (free_mature o n Fb Rt (S Q) z dst L1).
 unfold matureO. rewrite Nk,Ni,Nt. fold i t k. fold ka.
 replace (nextEight i) with b by (unfold b,nextEight;lia).
 replace (twoExtra t) with u by (unfold u,twoExtra;lia).
 exact Rel.
Qed.
End lin3h92_shift.

Module lin3h92_walk.
Import lin3e221_loop lin3r_rules lin3r_round lin3b2_rle lin3e13_turn lin3e20_asc lin3e223_place lin3e672_lean lin3e227_relay lin3h05_origin
 lin3h12_origin lin3h81_walk lin3h92_shift lin3e369_relay.
Local Opaque lin3e525_bridge.freeAt upperP freeAtO.
Theorem walk_budgetO o n Fb R Q z c T post :
 let k:=level n in
 first_dateO o k<=Q -> budgetO o n Q -> freeAtO o n Fb R Q z c ->
 walks (upperP k) (atDateO o k Q) z R post T ->
 exists dst,c -[tm]->+ dst /\ freeAtO o n Fb T (S Q) post dst.
Proof.
 intros k L Budget H W.
 pose proof H as A0. rewrite (free_mature o n Fb R Q z c L) in A0. unfold matureO,RelayAt in A0.
 pose proof (proj1 (proj2 (proj2 (proj2 (proj2 A0))))) as Next. clear A0.
 replace (nextEight (indexO o Q)) with (indexO o Q+8) in Next by (unfold nextEight;lia).
 replace (twoExtra (countO o Q)) with (S (S (countO o Q))) in Next by (unfold twoExtra;lia).
 destruct (open_upO _ _ _ _ _ _ _ H) as (s & x & Y & C & J & V & ->).
 unfold atDateO in W.
 specialize (W (Z.of_N (bigToken s x)) Y s x J eq_refl ltac:(fold k in V;lia)).
 rewrite N2Z.id in W.
 destruct (W _ (finite_leftO o n Fb Q)) as (Bs & b & R0 & Run & Ge & B & Gap).
 rewrite <- (lin3e13_turn.rs_tl0_rep (N.to_nat (b-2)) _) in Gap.
 destruct (shift_budgetO o n Fb Q s x Bs (repeat Tp (S (N.to_nat (b-2)))) _ T post
    L Budget Next C Ge eq_refl Gap) as (last & Move & F).
 exists last. split;[|exact F]. refine (progress_trans _ _ _ _ Run _).
 unfold Walk. unfold lin3w_wipe.CHr in Move.
 pose proof (lin3r_round.rs_repP (S (N.to_nat (b-2))) [] (den R0 0inf)) as U.
 rewrite app_nil_r in U. rewrite U in Move.
 replace (N.to_nat b) with (S (S (N.to_nat (b-2)))) by lia. exact Move.
Qed.
End lin3h92_walk.

Module lin3x03_budget.
Import lin3e35_kap lin3e36_res lin3e36_resK lin3e83_law lin3e137_cnt lin3e221_loop lin3e368_origin lin3e548_count lin3e653_find.
Local Open Scope Z_scope.
Local Notation turnsOKL := lin3h92_meter.turnsOKL.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Opaque P0K cntA.
Local Transparent pK.
Theorem budget_lineU n Q :
 (7<=level n)%nat -> (lin3h05_origin.first_dateO true (level n)<=Q+2)%nat -> turnsOKL (level n) Q=true -> lin3h92_shift.budgetO true n Q.
Proof.
 intros K FD T. pose proof (lin3i38_budget.charge_lateL _ _ T) as B.
 pose proof (stack_size n) as C. pose proof (psize (level n) ltac:(lia)) as D. unfold pK in C,D.
 split;[|split].
 - unfold lin3h05_origin.pairsO.
Local Transparent cntA.
unfold cntA in *.
Local Opaque cntA.
cbn [origin]. set (kl:=kL (S n)) in *. clearbody kl. set (p:=P0K (level n)) in *. clearbody p.
   set (k:=level n) in *. clearbody k. destruct (Nat.even (S n));lia.
 - unfold fitsK,PbK,pairBase,firstIndex,lin3h05_origin.pairsO,i0K. cbn [origin].
   pose proof (Nat.Div0.mul_div_le (level n) 2).
   set (p:=P0K (level n)) in *. clearbody p. set (k:=level n) in *. clearbody k. clear C. lia.
 - assert (E1:(lin3h05_origin.indexO true Q+8*2=17+8*(Q+2))%nat) by (unfold lin3h05_origin.indexO;cbn [origin];lia).
   assert (E2:(lin3h05_origin.countO true Q+2*2=2+2*(Q+2))%nat) by (unfold lin3h05_origin.countO;cbn [origin];lia).
   rewrite E1,E2.
   assert (F:(lin3h05_origin.first_dateO true (level n)<=Q+2)%nat).
   { exact FD. }
   apply (lin3h92_meter.gates_exactL (level n) Q ltac:(clear - K;lia) F). exact T.
Qed.
Local Opaque pK.
Theorem budget_beforeU n Q :
 (7<=level n)%nat -> (lin3h05_origin.first_dateO true (level n)<=Q+2)%nat -> (Q<lastTurnL (level n))%nat -> lin3h92_shift.budgetO true n Q.
Proof.
 intros K FD L. apply (budget_lineU n Q K FD).
 exact (proj2 (proj2 (lin3e653_find.boundary_spec (turnsOKL (level n)) (P0K (level n)))) Q L).
Qed.
End lin3x03_budget.

Module lin3x03_site.
Import Znumtheory Zpow_facts lin3b2_rle lin3e221_loop lin3e223_place lin3h05_origin lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3h15_base
 lin3h17_e546_gate.
Local Open Scope nat_scope.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Opaque lin3e227_relay.balanceAt.
Section Site.
Variables (n:nat) (CR:nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Local Notation mR := (markerAt 2 CR).
Local Notation QL := (lastTurnL ka).
Hypothesis K : 7<=ka.
Hypothesis Lim : forall Q, Q<CR -> @rootLimit true ka Q.
Hypothesis Over : ~ @rootLimit true ka CR.
Hypothesis First : lin3h68_root.rootFirstL true ka CR.
Lemma over_date : lin3h68_root.firstOverL true ka CR.
Proof. exact (conj Lim Over). Qed.
Lemma root_longU : lin3e665_align.durable d0 r0 CR.
Proof.
 assert (K7:7<=ka) by (clear - K;lia).
 intros v i L J B.
 pose proof (lin3h70_root.bottom_ageL true ka CR K7 over_date) as Age.
 destruct (lin3e323_land.bottom_ledger ka 3 ltac:(clear - K;lia)) as (_ & _ & _ & Act & _).
 apply Act;[|exact B].
 rewrite lin3h70_root.bottom_priceL by (clear - K;lia).
 pose proof (Nat.Div0.mul_div_le CR 2) as H.
 assert (I1:i<S v) by (clear - L J H;lia).
 assert (I2: @lin3h15_base.first_date true ka+S i<=S v) by (clear - L J Age H;lia).
 exact (proj2 (@lin3h15_e504_class.marker_class true ka (S v) i ltac:(clear - K;lia) I1) I2).
Qed.
Theorem root_keepU (t:nat) : lin3e716_iter.canKeep d0 r0 (CR+t) (savedCount d0 r0 CR mR t).
Proof.
 assert (K7:7<=ka) by (clear - K;lia).
 destruct (lin3h70_root.root_onceL true ka CR 0 K7 over_date First) as (Fit & Win). cbv zeta in Fit,Win.
 destruct (lin3h70_root.bottom_readyL true ka (PeanoNat.Nat.lt_le_incl _ _ K7)) as [V Rap].
 pose proof (lin3e675_turn.turn_forces _ _ _ Rap
   (lin3e675_zero.all_turns d0 r0 0 CR _ V eq_refl Rap Win CR ltac:(clear;lia))) as F.
 exact (lin3e716_iter.keep_later d0 r0 CR mR 0 V eq_refl Rap root_longU
   ltac:(unfold lin3e259_index.markerAt;pose proof (Nat.Div0.mul_div_le (CR+1) 2) as HH;clear - HH;lia)
   Fit F (lin3h70_root.root_marksL true ka CR K7 over_date) t).
Qed.
Lemma date_early : lin3h05_origin.first_dateO true ka<=CR.
Proof.
 pose proof (lin3h70_root.bottom_ageL true ka CR K over_date) as A.
 unfold lin3h15_base.first_date in A. change (@lin3h15_base.irr true) with true in A. clear - A. lia.
Qed.
Lemma free_split (FbN:N) R j z (c:Q*tape) T w :
 lin3h07_young.freeAtT n FbN R j z c -> runsZ up z R=runsZ up w T -> lin3h07_young.freeAtT n FbN T j w c.
Proof. intros H E. unfold lin3h07_young.freeAtT,lin3e20_zone.denZ in *. cbv zeta in *. rewrite <-E. exact H. Qed.
Hypothesis Late : CR<QL.
Lemma last_countU : savedCount d0 r0 CR mR (QL-CR)=wideMarker d0 r0 (QL-1).
Proof.
 remember (QL-CR) as j eqn:E. destruct j as [|j];[exfalso;clear - E Late;lia|].
 cbn [lin3e716_iter.savedCount]. f_equal. clear - E. lia.
Qed.
End Site.
End lin3x03_site.

Module lin3i39_tail.
Import lin3r_rules lin3r_round lin3b2_rle lin3e9_inv lin3e9_ret lin3e20_asc lin3e20_zone lin3e672_lean lin3h05_origin lin3h12_origin lin3h07_shift
 lin3h81_walk lin3e223_cycle lin3e369_relay lin3e221_loop lin3e223_place lin3e224_rear lin3e227_relay lin3h94_tail lin3e704_size lin3e704_hidden
 lin3e703_open lin3e703_balance lin3f01_enter lin3e221_blocks lin3e137_cnt lin3e83_law lin3e224_class lin3e308_test lin3e92_inv lin3e92_crossz
 lin3e36_res lin3e36_resK lin3e96_ind lin3e368_origin lin3e37_lean.
Local Opaque lin3e525_bridge.freeAt upperP freeAtO.
Definition beforeShiftO (o:bool) n Fb Q (out:side) c :=
 let ka:=level n in let b:=indexO o Q+8 in let u:=S (S (countO o Q)) in
 gates ka b u /\
 exists s x Bs a R,carryData ka b u s x /\ ge2 Bs /\ (2<=a)%N /\
 gapsR Bs ([S0]^^(N.to_nat (a-2)) *> den R 0inf)=[S0]^^(N.to_nat (bigToken s x-2)) *> out /\
 c=Walk (freeLeftO o n Fb Q) Bs a R.
Theorem shift_first o n Fb R Q z c T post :
 let k:=level n in
 first_dateO o k<=Q ->
 freeAtO o n Fb R Q z c ->
 walks (upperP k) (atDateO o k Q) z R post T ->
 exists dst,c -[tm]->+ dst /\ beforeShiftO o n Fb Q (denZ (upperP k) post T) dst.
Proof.
 intros k L H W.
 pose proof H as A0. rewrite (free_mature o n Fb R Q z c L) in A0. unfold matureO,RelayAt in A0.
 pose proof (proj1 (proj2 (proj2 (proj2 (proj2 A0))))) as Next. clear A0.
 replace (nextEight (indexO o Q)) with (indexO o Q+8) in Next by (unfold nextEight;lia).
 replace (twoExtra (countO o Q)) with (S (S (countO o Q))) in Next by (unfold twoExtra;lia).
 destruct (open_upO _ _ _ _ _ _ _ H) as (s & x & Y & C & J & V & ->).
 unfold atDateO in W.
 specialize (W (Z.of_N (bigToken s x)) Y s x J eq_refl ltac:(fold k in V;lia)).
 rewrite N2Z.id in W.
 destruct (W _ (finite_leftO o n Fb Q)) as (Bs & b & R0 & Run & Ge & B & Gap).
 eexists. split;[exact Run|]. split;[exact Next|].
 exists s,x,Bs,b,R0. exact (conj C (conj Ge (conj B (conj Gap eq_refl)))).
Qed.
End lin3i39_tail.

Module lin3v20_tail4.
Import lin3r_rules lin3r_round lin3k_phi lin3b2_rle lin3e13_turn lin3e20_asc lin3e93_sweep lin3h05_origin lin3h07_shift lin3e223_cycle lin3e222_pair
 lin3e787_stop lin3e787_first lin3e787_after lin3e221_loop lin3e223_place lin3e223_token lin3e224_rear lin3e227_relay lin3e222_child lin3h94_tail
 lin3f01_enter lin3e137_cnt lin3e35_kap lin3e83_law lin3e224_class lin3e308_test lin3e92_inv lin3e36_res lin3e36_resK lin3e96_ind lin3e368_origin.
Local Opaque lin3e525_bridge.freeAt upperP freeAtO.
Lemma large_line o n Q : first_dateO o (level n)<=Q ->
 largeExp (level n) (nextEight (indexO o Q+8)) (twoExtra (S (S (countO o Q)))).
Proof.
 intro L. assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 apply correct_dateO in L. unfold largeExp,nextEight,twoExtra,indexO,countO. lia.
Qed.
End lin3v20_tail4.

Module lin3x75_room.
Import lin3r_rules lin3e223_place lin3e221_loop lin3e20_zone lin3e92_crossz lin3e451_pairs lin3e478_moves lin3e705_trail lin3e37_lean lin3e108_l1s
 lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e35_kap lin3f01_tight lin3h94_tail lin3v09_head lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Transparent upperP.
Lemma refused_token ka i t :
 3<=ka -> 1<=t -> expOK i (2+t) -> (2^pK ka<=1280*Yq ka i (2+t))%Z -> (tokJ ka (i+2) (t+2)<capK ka)%Z.
Proof.
 intros K T E P. replace (t+2) with (2+t) by lia.
 assert (E2:(0<=lin3e134_tok.expZ (i+2) (2+t))%Z) by (unfold lin3e134_tok.expZ,expOK in *;lia).
 pose proof (lin3e134_tok.cross_Y ka K (i+2) (2+t) ltac:(lia) E2) as C.
 rewrite (lin3e134_tok.Yq_i2 ka K i (2+t) ltac:(unfold lin3e134_tok.expZ,expOK in *;lia)) in C.
 destruct (Z.lt_ge_cases (tokJ ka (i+2) (2+t)) (capK ka)) as [L|L];[exact L|].
 apply C in L. lia.
Qed.
Lemma cap_small ka : (capK ka=8*p4 (PK ka)+27)%Z.
Proof.
 unfold capK. rewrite lin3e83_law.p2_pow,p4_eq.
 replace (4*pK ka+7)%Z with (3+2*Z.of_nat (PK ka))%Z by (unfold pK,PK;lia).
 rewrite Z.pow_add_r,Z.pow_mul_r by lia. reflexivity.
Qed.
Lemma room_token ka i t g :
 3<=ka -> 1<=t -> expOK i (2+t) -> (2^pK ka<=1280*Yq ka i (2+t))%Z ->
 (3*p4 (upperP ka)<=Z.of_N g+2)%Z -> exactRoom ka i t g.
Proof.
 intros K T E P G. unfold exactRoom.
 pose proof (refused_token ka i t K T E P) as C. rewrite cap_small in C.
 pose proof (Z.mul_div_le (tokJ ka (i+2) (t+2)-14) 3 ltac:(lia)) as D.
 pose proof (lin3e216_room.compare_p4 (PK ka+4) (upperP ka) ltac:(unfold upperP,Pnx;lia)) as U.
 replace (PK ka+4) with (S (S (S (S (PK ka))))) in U by lia. rewrite !lin3e213_train.fourS in U.
 pose proof (lin3e213_train.four_pos (PK ka)) as F. lia.
Qed.
Local Opaque upperP.
Theorem finish_crossO_room o n l h a t g R c :
 let k:=level n in let i:=i0K k+(a-2) in
 4<=a -> 1<=t -> firstIndex o h=i0K k+a -> 2*h+4<=cntA (S n) o ->
 expOK i (2+t) -> (2^pK k<=1280*Yq k i (2+t))%Z -> exactRoom k i t g ->
 (L6K k<=g)%N ->
 TrL k a t g [] R (restAt k o (cntA (S n) o) h l) c ->
 exists dst,c -[tm]->* dst /\ tailAtO o n l h a t g R dst.
Proof.
 intros k i A T X N E Y Fits Pay Start.
 set (m:=S n) in *. set (u:=turnsLeftO o m h) in *.
 assert (K:3<=k) by (unfold k,level;lia).
 assert (M:m+3=k) by (unfold m,k,level;lia).
 destruct (turns_specO o m h N) as (U & L). fold u in U,L.
 assert (Z:cntA m o+origin o=i0K k+a+2*u+leftCountO o m)
   by (unfold firstIndex in X;lia).
 pose proof (align_lastO o m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_casesO o m) as (B & D). rewrite M in D.
 pose proof (fits_endO o m a u A ltac:(rewrite M;exact Z)) as F. rewrite M in F.
 assert (UU:turnsLeftO o m h=u) by reflexivity. destruct u as [|v];[lia|].
 pose proof (count_tight k i t _ _ v B D E H Y) as J.
 assert (Exp:expOK i (t+1)) by (unfold expOK in *;lia).
 pose proof (exact_ready k _ _ v i t g K B D J (or_intror Fits) H Exp Pay) as Ok.
 unfold restAt in Start. rewrite X,L in Start.
 replace (2*h+2*S v+leftCountO o m-2*h) with (2*S v+leftCountO o m) in Start by (clear - A L N m;lia).
 rewrite (pair_suffix k l (S v) a (leftCountO o m) K) in Start.
 pose proof (plan_length k (tailOffsetO o m) v) as Len.
 rewrite <-Len in Start.
 destruct (trl_era k _ K F (plan k (tailOffsetO o m) v) a t g [] R _ c A
    ltac:(rewrite Len;lia) Exp Ok Start) as (dst & Run & End).
 rewrite Len in End.
 rewrite (last_count _ _ _ _ _ B D) in End.
 exists dst. split;[exact Run|]. unfold tailAtO. fold m k i.
 replace (turnsLeftO o m h) with (S v) by (clear - A UU m;lia). replace (S v-1) with v by lia.
 exact End.
Qed.
End lin3x75_room.

Module lin3x75_band.
Import lin3e83_law lin3e227_relay lin3e308_gate lin3e308_test lin3e221_loop lin3e368_origin lin3e787_stop lin3h05_origin lin3h92_meter.
Local Open Scope Z_scope.
Local Opaque pK lin3e35_kap.P0K Yq lastTurnL.
Theorem line_one_refused n :
 let k:=level n in let Q:=lastTurnL k in let y:=measuredL k Q in
 (7<=k)%nat -> (first_dateO true k<=Q)%nat -> 2^pK k<=5*y ->
 ~lin3e221_blocks.enables k (nextEight (indexO true Q+8)) (twoExtra (S (S (countO true Q)))).
Proof.
 intros k Q y K FD B.
 pose proof (lin3v20_tail4.large_line true n Q FD) as Lg. fold k in Lg.
 set (i:=nextEight (indexO true Q+8)) in *. set (t:=twoExtra (S (S (countO true Q)))) in *.
 assert (Ei:i=(17+8*(Q+2))%nat) by (unfold i,nextEight,indexO;cbn [origin];clear;lia).
 assert (Et:t=(2+2*(Q+2))%nat) by (unfold t,twoExtra,countO;cbn [origin];clear;lia).
 pose proof (four_valid _ _ _ Lg) as Vd.
 assert (U:amount k i t=y) by (rewrite Ei,Et;exact (meter_formulaL k (Q+2))).
 rewrite crossing_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite U. clear - B. generalize dependent (2^pK k). intros. lia.
Qed.
End lin3x75_band.
