(* 37 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c3_to_d28_climb d0_to_e12_ret d31_to_e16_pi d40_to_r20_jumpc e106_to_e194_cut
 e116_to_e208_marker e126_to_e402_gate e12_to_e17_bval e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e200_to_i39_walk e208_to_e371_end
 e213_to_e220_choice e222_to_e364_carry e224_to_e483_uniform e227_to_e335_child e227_to_e610_mature e229_to_e233_mark e229_to_e302_slope
 e229_to_e549_four e22_to_e122_dig e232_to_e493_land e234_to_h08_back e235_to_e538_residue e239_to_e506_start e249_end_to_fall e26_to_e485_digits
 e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e30_to_e40_chk e36_to_e78_old e38_to_e579_speed e499_to_e512_hit e503_to_e538_tests
 e505_to_e537_single e51_to_e93_frz e52_to_e53_q3 e82_to_e456_cap e82_to_e90_run e84_to_zq_form e92_to_e509_factor e93_to_e612_life m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e246_stop.
Import lin3e227_relay lin3e228_loop lin3e236_fresh lin3e236_turns lin3e239_band lin3e241_size lin3e221_loop lin3e245_fire lin3e243_affine
 lin3e243_place lin3e244_five lin3e245_path lin3e246_short lin3e245_guard lin3e245_window lin3e229_test lin3e237_affine lin3r_rules lin3b2_rle
 lin3e223_cycle lin3e246_phase lin3e229_window lin3e243_cycle lin3e243_range lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition FourthState ka N k i t m l r a w stage :=
 exists rs y,
 let st:=triple ka i t rs y in
 length rs=m /\ rs<>[] /\ ready4 ka i t rs y /\
 synced ka (last rs 0%Z) (Z.of_nat (y-2)) /\
 passesU ka w (balanceAt ka (thrice nextEight i) (thrice twoExtra t)) st /\
 FourthPhase ka N k i t l rs y (shift3 ka 4 r) (both3 ka r a) a stage.
Theorem climb_contact n N k i t m l Rt r h a c j w w' :
 let ka:=level n in
 lifts ka w -> lifts3 ka w' -> 2*thrice fourMore (twelve fourMore k)<=N ->
 lin3e228_loop.window ka i t (15+j) -> 2<=j -> 8+m<=17*j ->
 6<=h -> series3 ka r h -> (p4 (odd4 n)<=Z.of_nat a<=10*p4 (odd4 n))%Z ->
 ThirdLoop n N k i t m l Rt (shift3 ka 1 r) (zone3 ka (freshL [] a)) c ->
 exists dst, c -[tm]->+ dst /\
 FourthState ka N (twelve fourMore k) (twelve nextEight i) (twelve twoExtra t)
   (6+m) l r a w (stoppedOdd (fourthSize ka) (den Rt 0inf) dst).
Proof.
 intros ka W W' J V A L D F (Y & U) H.
 destruct (rise_path n N k i t m l Rt r h a c j w w' W W' J V A L D F Y H)
   as (mid & P & rs & y & Len & Ne & Ready & Sync & Test & Meet).
 set (b:=shift3 ka 1 r).
 pose proof (F 1 ltac:(lia)) as B. fold b in B.
 pose proof (proj2 (initial_front n b a 0%N Y B)) as S0a.
 destruct (seed3 ka r h a ltac:(lia) F S0a) as (_ & _ & Al).
 destruct (short_guards n r h 2 b a D F B U Al) as (Narrow & Short).
 pose proof (proj1 (front_guards n r h 2 b a w' D F W' (proj1 (allows_range _ _ B)) Y Al)) as Pass.
 destruct (fourth_stop ka N (twelve fourMore k) (twelve nextEight i) (twelve twoExtra t) l
    Rt rs y (shift3 ka 4 r) (both3 ka r a) a w' mid ltac:(unfold ka,level;lia)
    Pass Narrow Short Meet) as (dst & Q & R).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ P Q)|].
 exists rs,y. exact (conj Len (conj Ne (conj Ready (conj Sync (conj Test R))))).
Qed.
End lin3e246_stop.

Module lin3e247_move.
Import lin3e221_loop lin3e233_end lin3e233_pass lin3e232_odd lin3e233_middle lin3e233_word lin3e243_rear lin3e245_fire lin3r_rules lin3t_round
 lin3b1_jump lin3e107_cfold lin3e194_cut lin3e190_merge lin3e246_phase lin3e246_stop lin3e247_train lin3e93_sweep.
Local Open Scope nat_scope.
Definition Phase4 := (Q*tape)%type -> side -> N -> N -> N -> Prop.
Theorem move4 ka N k i t m l r a w (P R:Phase4) c :
 (forall l' s b G, (s<=2*LpN (fourthSize ka))%N ->
    P c l' s b G -> exists dst, c -[tm]->* dst /\ R dst l' s b G) ->
 FourthState ka N k i t m l r a w (P c) ->
 exists dst, c -[tm]->* dst /\ FourthState ka N k i t m l r a w (R dst).
Proof.
 intros Act (rs & y & Len & Ne & Ready & Sync & Test & g & gf & u & x & Bs & rho & v &
    s & inc & h & hf & Bs' & rho' & v' & s' & inc' & E & J & L & T & M & Y &
    D & Z0 & L' & T' & M' & Y' & B).
 destruct (Act _ _ _ _ (proj1 (proj1 M')) B) as (dst & Run & Out).
 exists dst. split;[exact Run|].
 exists rs,y. split;[exact Len|]. split;[exact Ne|]. split;[exact Ready|].
 split;[exact Sync|]. split;[exact Test|].
 exists g,gf,u,x. exists Bs,rho,v,s,inc. exists h,hf,Bs',rho'. exists v',s',inc'.
 split;[exact E|]. split;[exact J|]. split;[exact L|]. split;[exact T|].
 split;[exact M|]. split;[exact Y|]. split;[exact D|]. split;[exact Z0|].
 exact (conj L' (conj T' (conj M' (conj Y' Out)))).
Qed.
End lin3e247_move.

Module lin3e247_paid.
Import lin3e38_lvk lin3e213_train lin3e221_loop lin3e233_mark lin3e233_train lin3e233_middle lin3e243_rear lin3e245_fire lin3e197_span lin3r_rules
 lin3e246_phase lin3e246_stop lin3e247_train lin3e82_tok lin3e247_move lin3e93_sweep.
Local Open Scope nat_scope.
Definition paid4 p:=Z.to_nat (p4 p).
Lemma paid4_eq p : Z.of_nat (paid4 p)=p4 p.
Proof. unfold paid4. rewrite Z2Nat.id;[reflexivity|pose proof (four_pos p);lia]. Qed.
Definition rest5 p b r := [S0]^^(b-paid4 p) *> r.
Definition size5 q p:=3+z3 q p.
Definition signal5 q p I b:=(-32*train3 p I-48+128*p4 (z3 q p)-Z.of_nat b)%Z.
Lemma signal_band q p I b :
 let f:=size5 q p in let V:=signal5 q p I b in
 scales3 q p -> lin3e233_middle.middle q I -> (Z.of_nat b<=p4 (z3 q p))%Z ->
 (p4 f<=3*V /\ 16*V<=31*p4 f)%Z.
Proof.
 intros f V A M H.
 destruct (train3_range q p I A M) as (_ & B & J).
 set (z:=z3 q p) in *.
 assert (K:5<=z) by (unfold z,z3;destruct A;lia).
 pose proof (lin3e38_lvk.p4_lin z K) as T. rewrite <-p4_eq in T.
 assert (R:(p4 f=64*p4 z)%Z) by (change (p4 (S (S (S z)))=64*p4 z)%Z;rewrite !fourS;lia).
 unfold signal5 in V. fold z in V. lia.
Qed.
End lin3e247_paid.

Module lin3e247_value.
Import lin3e38_lvk lin3e233_mark lin3e233_train lin3e233_end lin3e233_middle lin3r_rules lin3e17_any lin3e190_merge lin3e82_tok lin3e213_contact
 lin3e247_paid lin3e82_word lin3e93_sweep.
Local Open Scope nat_scope.
Definition debt5 q p I b := (signal5 q p I b-base (size5 q p))%Z.
Lemma data5 q p I b W G u :
 let f:=size5 q p in let V:=signal5 q p I b in let x:=N.to_nat G+(b-paid4 p) in
 scales3 q p -> lin3e233_middle.middle q I ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 q p))%Z ->
 Rep (lin3e233_end.after3 q p I (paid4 p)) W G ->
 data KE [] f (value f (debt5 q p I b)) (full KE [] W u x) W u x /\
 (0<debt5 q p I b)%Z.
Proof.
 intros f V x A M (H & J) (X & L & _ & E).
 pose proof (signal_band q p I b A M J) as (D & B).
 pose proof (proj1 (end3_price _ _ A)) as T.
 set (z:=z3 q p) in *.
 change (length W=f) in L.
 change (Eh [] W=(-32*train3 p I-48+128*p4 z-Z.of_nat (paid4 p)+Z.of_N G)%Z) in E.
 unfold Eh in E. change (hv []) with 0%Z in E. rewrite Z.mul_0_l,Z.sub_0_r in E.
 assert (F:f=3+z) by reflexivity.
 assert (K:5<=z) by (unfold z,z3;destruct A;lia).
 pose proof (lin3e38_lvk.p4_lin f ltac:(lia)) as R. rewrite <-p4_eq in R.
 pose proof (paid4_eq p) as U. pose proof (base_range f) as C.
 assert (Z0:(0<=mdZ (Z.of_nat z))%Z) by (unfold mdZ;nia).
 assert (Y:(Ew W-Z.of_nat x=V)%Z) by (unfold x,V,signal5;fold z;lia).
 split.
 - split;[exact X|]. split;[reflexivity|]. split;[exact L|].
   split;[unfold room,x in *;lia|]. split;[|reflexivity].
   unfold value,debt5. fold f V. lia.
 - unfold debt5. fold f V. lia.
Qed.
Theorem contact5 q p I b W G u l r :
 let f:=size5 q p in let D:=debt5 q p I b in
 let B:=full KE [] W u (N.to_nat G+(b-paid4 p)) in
 scales3 q p -> lin3e233_middle.middle q I ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 q p))%Z ->
 Rep (lin3e233_end.after3 q p I (paid4 p)) W G ->
 ready f D B /\
 cfgS (lin3e233_end.after3 q p I (paid4 p)) W l u
   ([S0]^^(N.to_nat G) *> rest5 p b r) -[tm]->* point f D B l r.
Proof.
 intros f D B A M H R.
 destruct (data5 q p I b W G u A M H R) as (X & T).
 unfold rest5. rewrite <-zsplit. exact (canonical f D B W u _ l r T X).
Qed.
End lin3e247_value.

Module lin3e249_cross.
Import lin3e221_loop lin3e233_train lin3e233_end lin3e233_pass lin3e232_odd lin3e233_middle lin3e233_word lin3e245_fire lin3r_rules lin3t_round
 lin3b1_jump lin3e107_cfold lin3e194_cut lin3e190_merge lin3e246_stop lin3e247_train lin3e213_contact lin3e247_move lin3e247_paid lin3e249_guard
 lin3e249_room lin3e249_fall lin3e247_value lin3e93_sweep.
Local Open Scope nat_scope.
Definition sent5 q p b v dst l s m G :=
 let F:=FO q t1 in let U:=offset F s (N.to_nat G) in let j:=stopAt F U in let h:=remGap F U in
 let B:=mass F s (N.to_nat m) (N.to_nat G) in let I:=atOdd q s G in
 let st:=lin3e233_end.after3 q p I (paid4 p) in
 let D:=debt5 q p I b in let f:=size5 q p in
 oddHit q j h (shortOdd q s G) /\ lin3e233_middle.middle q I /\
 exists W Z u X,
 let B':=full KE [] W u (N.to_nat Z+(b-paid4 p)) in
 Rep (firstOdd q I) X (N.of_nat h) /\ Rep st W Z /\
 u+clS st W+N.to_nat Z=B-(cellsFN F j+h)+clS (firstOdd q I) X+h+olen1 (lastObj p (paid4 p)) /\
 ready f D B' /\ exists a, (2<=a)%N /\ Z.of_N a=token5 f v D B' /\
 dst=overflow5 l (final5 (v+f)) a.
End lin3e249_cross.

Module lin3e275_amount.
Import lin3t_round lin3b1_jump lin3e216_room lin3e249_fall lin3e249_room lin3e247_paid lin3e213_contact lin3e249_guard lin3e249_range lin3e249_end
 lin3e249_pass lin3e213_train lin3r20_round lin3e38_lvk lin3e239_cells lin3e190_merge lin3e214_end lin3e240_guard lin3e107_cfold lin3e233_pass
 lin3e233_mark lin3e233_word lin3e233_train lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma short_amount q p I b B X t j :
 scales3 q p -> Z.of_nat B<=8192*p4 q -> (t<=3)%nat ->
 Rep (firstOdd q I) X (N.of_nat t) -> Z.of_nat b<=p4 (z3 q p) ->
 Z.of_nat ((B-(j+t))+clS (firstOdd q I) X+t+
    olen1 (lastObj p (paid4 p))+(b-paid4 p))<=9000*p4 (size5 q p).
Proof.
 intros H M U R D.
 pose proof (object_bound q p I X t (paid4 p) H R) as O.
 rewrite paid4_eq in O.
 destruct H as (P & Q).
 pose proof (compare_p4 p q ltac:(lia)).
 pose proof (compare_p4 q (size5 q p) ltac:(unfold size5,z3;lia)).
 pose proof (compare_p4 (z3 q p) (size5 q p) ltac:(unfold size5;lia)).
 pose proof (four_pos q). lia.
Qed.
Lemma token5_upper q p D B a :
 scales5 q p -> within5 q (value q D) ->
 Z.of_nat B<=9000*p4 q -> Z.of_N a=token5 q p D B ->
 Z.of_N a<=64*p4 (p+q).
Proof.
 intros H M U E.
 pose proof (proj1 (proj2 (train5_bounds _ _ _ H M))) as R.
 pose proof (proj2 (proj2 (wake_space _ _ (proj1 H)))) as T.
 set (z:=(p+q)%nat) in *.
 assert (G:(lin3e190_merge.bias [] (final5 z) tE= -4*Z.of_nat (final5 z)-8)%Z).
 { unfold lin3e190_merge.bias,lin3e190_merge.normal. cbn [baseF tlen tc length]. lia. }
 unfold token5,endV5 in E. fold z in E. rewrite G in E.
 destruct H as ((P & Q) & _).
 pose proof (lin3e38_lvk.p4_lin p ltac:(lia)) as L. rewrite <-p4_eq in L.
 pose proof (compare_p4 p q ltac:(lia)).
 pose proof (compare_p4 (10+q) z ltac:(unfold z;lia)) as C.
 rewrite p4plus in C. change (p4 10) with 1048576 in C.
 unfold word5 in E. pose proof (four_pos q). lia.
Qed.
End lin3e275_amount.

Module lin3e279_suffix.
Import lin3e233_mark lin3e233_train lin3e233_end lin3e233_pass lin3e233_middle lin3e233_word lin3e51_sweepv lin3r_rules lin3t_round lin3b1_jump
 lin3e107_cfold lin3e194_cut lin3e190_merge lin3e246_phase lin3e213_contact lin3e247_paid lin3e249_guard lin3e249_fall lin3e247_value lin3e249_cross
 lin3e93_sweep.
Local Open Scope nat_scope.
Definition train_suffix p b v :=
 objsV [lastObj p (paid4 p)] (rest5 p b (lin3e52_even.fzV (S v) 0inf)).
Definition train_room q p b v :=
 scales3 q p /\ scales5 (size5 q p) v /\ (2*p4 p<=Z.of_nat b<=p4 (z3 q p))%Z.
Local Opaque p4 size5 signal5 lin3e249_room.final5 overflow5.
Theorem short_send q p b v c l s m G : train_room q p b v ->
 stoppedOdd q (train_suffix p b v) c l s m G ->
 exists dst, c -[tm]->* dst /\ sent5 q p b v dst l s m G.
Proof.
 intros (A & H & B) (Hit & M & ->).
 set (F:=FO q t1) in *.
 set (U:=offset F s (N.to_nat G)) in *.
 set (j:=stopAt F U) in *. set (h:=remGap F U) in *.
 set (x:=mass F s (N.to_nat m) (N.to_nat G)-(cellsFN F j+h)) in *.
 set (r:=lin3e52_even.fzV (S v) 0inf).
 destruct (odd_word q j h s G ltac:(destruct A;lia) Hit M) as (X & R & C).
 destruct (vobjXC_ok _ _ _ (end3 q p _ (paid4 p) A M
   (Z.eq_le_incl _ _ (eq_sym (paid4_eq p)))) X _ R l x (rest5 p b r))
   as (W & Z & u & Y & Run & T).
 rewrite Nat2N.id in Run,T. unfold train_suffix. fold r. rewrite C.
 destruct (contact5 q p _ b W Z u l r A M B Y) as (E & D).
 assert (J:within5 (size5 q p) (value (size5 q p) (debt5 q p (atOdd q s G) b))).
 { unfold value,debt5. rewrite Z.sub_add. exact (signal_band q p _ b A M (proj2 B)). }
 destruct (overflowV _ _ _ _ l H J E) as (a & L & V & Move).
 eexists. split.
 - exact (evstep_trans _ _ _ _ Run (evstep_trans _ _ _ _ D (progress_evstep _ _ _ Move))).
 - split;[exact Hit|]. split;[exact M|]. exists W,Z,u,X.
   split;[exact R|]. split;[exact Y|]. split;[exact T|]. split;[exact E|].
   exists a. exact (conj L (conj V eq_refl)).
Qed.
End lin3e279_suffix.

Module lin3e279_rows.
Import lin3e249_cross lin3e277_rows lin3e276_enter lin3e258_forecast lin3e41_tow lin3e279_suffix lin3e230_cost lin3r_rules lin3r_round lin3b2_rle
 lin3e20_zone lin3e257_gate lin3e257_budget lin3e20_asc lin3e276_trail lin3e9_inv.
Local Open Scope nat_scope.
Fixpoint child_size (ds:list ldat) :=
 match ds with
 | [] => 0
 | d::t => match t with []=> S (Pnx (dP d)) | _::_=>child_size t end
 end.
Fixpoint sent_rows ds ss r s n l p b v0 dst {struct ds} : Prop :=
 match ds,ss with
 | d::tail,(rs,G,Some g,Some gf)::t=>
    let P:=dP d in let x:=outR d r (length rs) in
    let v:fields:=(length rs,G,Some g,Some gf) in
    exists Bs u m,
    left_labels P rs r s n Bs /\ ge2 Bs /\ measured_child P x g u m /\
    match tail with
    | []=>t=[] /\ sent5 (S (Pnx P)) p b v0 dst
                        (ls l (btoks Bs)) u m (Z.to_N (thirdGap P gf))
    | _::_=>sent_rows tail t (forecast d r v) u m (ls l (btoks Bs)) p b v0 dst
    end
 | _,_=>False
 end.
Local Opaque sent5 lin3e246_phase.stoppedOdd left_labels measured_child thirdGap.
Lemma rows_send ds ss r s n l Rt p b v c :
 train_room (child_size ds) p b v -> den Rt 0inf=train_suffix p b v ->
 stopped_rows ds ss r s n l Rt c ->
 exists dst, c -[tm]->* dst /\ sent_rows ds ss r s n l p b v dst.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l H E T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] u];try contradiction.
 destruct T as (Bs & a & m & X & Y & Z0 & T).
 destruct t as [|e t].
 - destruct T as (-> & T). rewrite E in T.
   destruct (short_send (S (Pnx (dP d))) p b v c _ _ _ _ H T) as (dst & Path & Sent).
   exists dst. split;[exact Path|]. exists Bs,a,m.
   exact (conj X (conj Y (conj Z0 (conj eq_refl Sent)))).
 - destruct (IH u _ _ _ _ H E T) as (dst & Path & Sent).
   exists dst. split;[exact Path|]. exists Bs,a,m.
   exact (conj X (conj Y (conj Z0 Sent))).
Qed.
End lin3e279_rows.

Module lin3e351_odd.
Import lin3e16_turn lin3e38_lvk lin3e213_train lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3e17_any lin3r19_jump lin3e9_unit lin3r20_jumpc
 lin3e15_psi lin3e82_word lin3e233_word lin3e233_middle lin3e232_odd lin3e196_contact lin3e122_dig lin3e136_gap lin3e65_child lin3e190_merge
 lin3e107_cfold lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem odd_exact q j h s G : (5<=q)%nat ->
 oddHit q j h (shortOdd q s G) -> middle q (atOdd q s G) ->
 exists W, Rep (firstOdd q (atOdd q s G)) W (N.of_nat h) /\
 clS (firstOdd q (atOdd q s G)) W=cellsFN (FO q t1) j /\
 forall l m r, scene (FO q t1) j l m h r =
 cfgS (firstOdd q (atOdd q s G)) W l m ([S0]^^h *> r).
Proof.
 intros Q (_ & (_ & J) & _ & _ & D) (L & _).
 pose proof (used_psi (FO q t1) j j (or_intror eq_refl) J (N.le_refl _)) as E.
 rewrite N.sub_diag,!psi_t1 in E. unfold shortOdd in D.
 assert (P:psi (FO q tE) j-Z.of_nat h=psi (FO q tE) s-Z.of_N G) by lia.
 pose proof (lin3e38_lvk.p4_lin q Q) as V. rewrite <-p4_eq in V.
 unfold atOdd in L. rewrite fourS in L.
 assert (H:(N.to_nat j<=2*Lp q)%nat).
 { change (j<=2*LpN q)%N in J. rewrite LpN_eq in J. lia. }
 destruct (upper_region q _ H ltac:(rewrite UO_psi by exact H;rewrite N2Nat.id,<-p4_eq,fourS;lia))
   as (W & R & T & X & A).
 apply (f_equal N.of_nat) in A. rewrite !N2Nat.id in A.
 destruct (identify [0%nat] q t1 W eq_refl R T X (or_intror eq_refl)) as (_ & _ & C & M).
 change (phiFN (FO q t1) (stOf q true (idx W))=((2%nat::[0%nat])++dg W++[0%nat],t1)) in C.
 rewrite A in C.
 change (psi (FO q t1) (stOf q true (idx W))=Ew W+lin3e190_merge.bias [0%nat] q t1) in M.
 rewrite A,psi_t1 in M. unfold lin3e190_merge.bias in M.
 change (psi (FO q tE) j-1=Ew W+lin3r20_jumpc.Kc (FO q t1) (regN true)) in M.
 rewrite Kc_hb,<-p4_eq in M.
 exists W. split.
 - split;[intro Z0;rewrite Z0 in T;cbn in T;lia|]. split;[exact T|]. split;[reflexivity|].
   unfold Eh,atOdd. change (hv [0%nat]) with 0. lia.
 - split.
   + unfold cellsFN. rewrite C. reflexivity.
   + intros l m r. unfold scene. rewrite C. unfold cfgS,firstOdd. rewrite cfgK_P by discriminate. reflexivity.
Qed.
End lin3e351_odd.

Module lin3e351_mass.
Import lin3e233_pass lin3t_round lin3b1_jump lin3r13_psi lin3r20_round lin3e107_cfold lin3e194_cut lin3e190_merge lin3e249_room lin3e249_fall
 lin3e249_pass lin3e249_end lin3e200_gap lin3e212_upper lin3e17_val.
Local Open Scope nat_scope.
Lemma object_mod p b : (Z.of_nat (olen1 (lastObj p b)) mod 4=(Z.of_nat b+3) mod 4)%Z.
Proof.
 unfold lastObj. cbn [olen1]. rewrite Nat2N.id.
 pose proof (lin3e212_upper.train_cost (dtsN (S (S p)))) as T.
 rewrite dtsN_length in T. destruct (sum_four (S (S p))) as (k & K). lia.
Qed.
Lemma fits_stop F s m g :
 let U:=offset F s g in
 famOK F -> (s<=maxSN F)%N ->
 cellsFN F (stopAt F U)+remGap F U<=mass F s m g.
Proof.
 intros U K S0.
 assert (P:(U<=psi F s)%Z) by (unfold U,offset;lia).
 pose proof (increasing F s _ K (N.le_refl _) S0) as Q.
 pose proof (stop_spec F U ltac:(lia)) as A.
 pose proof (cutoff_le _ _ _ _ s K A P) as J.
 destruct A as (_ & E & _).
 assert (R:U=(3*Z.of_N s-Z.of_nat (cellsFN F s)-Z.of_nat g)%Z) by reflexivity.
 unfold offset,psi in E. unfold mass. lia.
Qed.
Lemma token_mod q p D B :
 (token5 q p D B mod 4=(Z.of_nat B+3) mod 4)%Z.
Proof.
 unfold token5,endV5,word5.
 assert (G:(lin3e190_merge.bias [] (final5 (p+q)) tE= -4*Z.of_nat (final5 (p+q))-8)%Z).
 { unfold lin3e190_merge.bias,lin3e190_merge.normal. cbn [baseF tlen tc length]. lia. }
 rewrite G. lia.
Qed.
End lin3e351_mass.

Module lin3h15_e507_choose.
Import lin3e19_cert lin3e20_zone lin3e27_law lin3e34_tr lin3e503_direct lin3e505_raw lin3e223_place lin3e38_fin lin3e41_tow lin3e255_tick lin3e257_div
 lin3e257_gate lin3e30_e2c lin3e36_deb lin3e505_step lin3e35_cst lin3h15_base lin3h15_e504_update lin3h15_e505_pay lin3h15_e505_step.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Section Line.
Context {LINE_ : Line}.
Local Notation drop_row := (@lin3h15_e504_update.drop_row LINE_).
Local Notation last_out := (@lin3h15_e505_pay.last_out LINE_).
Local Notation safe_row := (@lin3h15_e505_pay.safe_row LINE_).
Lemma chosen_carry ka Q m G g gf z z' a h k :
 (6<=ka)%nat -> (40+16*S Q<=12*ka)%nat -> (m<=Q)%nat ->
 fundsAt ka Q (m,G,Some g,Some gf) -> canLand ka Q m ->
 let u:=exitPay ka Q m in
 merge_test (upperP ka) (D02K ka) u ->
 enough (root ka a h k) u g gf -> emit (upperP ka) u g gf z z' ->
 moved ka Q (m,G,Some g,Some gf) z z'.
Proof.
 intros K H M B A u F ((Y & W & C) & D & E & R) U.
 pose proof (safe_row ka Q m K H M A) as L.
 set (P:=upperP ka) in *.
 assert (P4:(4<=P)%nat) by (unfold P,upperP,Pnx;lia).
 pose proof (lvk2_K ka ltac:(lia)) as V. fold (upperP ka) P in V.
 destruct B as (J & B). subst G.
 set (d:=root ka a h k) in *.
 assert (T0:debB (2*P+3)=true) by (apply debB_all;lia).
 assert (H0:0<=U16' P) by (rewrite U16'_fast;apply hu16c_gen;lia).
 pose proof (fun X=>raw_carry P _ _ _ _ _ _ _ _ _ V P4 X _ _ g gf z
    (dkc d) (djc d) (dkk d) (Z.to_N (token P u g)) z' (conj eq_refl B) L T0) as T.
 cbv zeta in T. unfold P in T.
 rewrite (last_out ka Q m K M),drop_row in T by assumption.
 fold P u in T.
 destruct (exact_fees P u g) as (X1 & X2).
 assert (J:B0of P (M2K ka)<=Z.of_N (Z.to_N (token P u g)-2)).
 { change (B0of P (M2K ka)<=token P u g-2) in R. clear - R. lia. }
 pose proof (fun X=>T X F Y W C D H0 _ _ X1 X2 U J) as T1.
 split;[exact (proj2 (T1 0))|intro X;exact (proj1 (T1 X))].
Qed.
End Line.
End lin3h15_e507_choose.

Module lin3h15_e507_lift.
Import lin3e503_direct lin3e223_place lin3e38_fin lin3e255_tick lin3e257_gate lin3e257_budget lin3e257_forget lin3e505_step lin3h15_base
 lin3h15_e505_pay lin3h15_e505_step lin3h15_e505_turn.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt.
Section Line.
Context {LINE_ : Line}.
Local Notation move_place := (@lin3h15_e505_step.move_place LINE_).
Local Notation move_merge := (@lin3h15_e505_step.move_merge LINE_).
Local Notation paid_since := (@lin3h15_e505_turn.paid_since LINE_).
Local Notation chosen_carry := (@lin3h15_e507_choose.chosen_carry LINE_).
Definition send ka Q (v:fields) z z' :=
 let '(m,G,a,b):=v in
 match a,b with
 | Some g,Some gf=>let u:=exitPay ka Q m in
     (exists a h k, enough (root ka a h k) u g gf) /\ emit (upperP ka) u g gf z z'
 | _,_=>z'=z
 end.
Theorem choose_move ka Q v z z' :
 6<=ka -> 40+16*S Q<=12*ka -> markers v<=Q ->
 fundsAt ka Q v -> legacy ka Q v -> send ka Q v z z' ->
 moved ka Q v z z'.
Proof.
 destruct v as [[[m G] a] b]. intros K H M B [A X] F. change (m<=Q) in M.
 assert (L:canLand ka Q m).
 { intros j J. destruct (le_dec (first_date ka+j) Q) as [D|D].
   - exact (proj1 (paid_since ka Q j K H D)).
   - apply A;lia. }
 destruct a as [g|].
 - assert (R:merge_test (upperP ka) (D02K ka) (exitPay ka Q m)).
   { destruct (le_dec (first_date ka+m) Q) as [D|D].
     - exact (proj2 (paid_since ka Q m K H D)).
     - apply X;lia. }
   destruct b as [gf|].
   + destruct F as ((a & h & k & D) & U).
     exact (chosen_carry ka Q m G g gf z z' a h k K H M B L R D U).
   + change (z'=z) in F. subst z'. exact (move_merge ka Q m G g z K H M B L R).
 - change (z'=z) in F. subst z'. exact (move_place ka Q m G b z K H M B L).
Qed.
End Line.
End lin3h15_e507_lift.

Module lin3h15_e525_root.
Import lin3e20_zone lin3e223_place lin3e255_tick lin3e257_gate lin3e257_budget lin3e525_tick lin3h15_base lin3h15_e504_ok lin3h15_e505_pay
 lin3h15_e505_turn lin3h15_e505_survive lin3h15_e506_prefix lin3h15_e507_lift.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.c2K lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e38_k2.kap2K lin3e504_age.aged lin3e9_unit.KR
 lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD lin3e227_relay.balanceAt lin3h15_e504_hist.due.
Section Line.
Context {LINE_ : Line}.
Definition call ka Q (v:fields) z z' :=
 let '(m,G,a,b):=v in
 match a,b with
 | Some g,Some gf=>let u:=exitPay ka Q m in
   (exists i j k, enough (root ka i j k) u g gf) /\
   Rise (Pnx (upperP ka)) (further (upperP ka) u g gf) z z'
 | _,_=>z'=z
 end.
Lemma call_send ka Q v z z' : call ka Q v z z' -> send ka Q v z z'.
Proof.
 destruct v as [[[m G] [a|]] [b|]];try exact (fun H=>H).
 intros [A X]. split;[exact A|]. exact (rise_sound _ _ _ _ X _).
Qed.
End Line.
End lin3h15_e525_root.

Module lin3x03_u_e525_root.
Import lin3e503_direct lin3e223_place lin3e38_fin lin3e505_cross lin3e505_clock lin3h15_base lin3h15_e504_hist lin3h15_e504_class lin3h15_e504_ok
 lin3h15_e505_pay lin3h15_e505_turn lin3h15_e505_survive lin3h15_e506_prefix.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.c2K lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e38_k2.kap2K lin3e504_age.aged lin3e9_unit.KR
 lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD lin3e227_relay.balanceAt due.
Section Line.
Context {LINE_ : Line}.
Local Notation safe_row := (@lin3h15_e505_pay.safe_row LINE_).
Local Notation paid_since := (@lin3h15_e505_turn.paid_since LINE_).
Local Notation old_exact := (@lin3h15_e505_survive.old_exact LINE_).
Local Notation payments_iff := (@lin3h15_e506_prefix.payments_iff LINE_).
Lemma root_legacy ka Q v : 6<=ka -> ordinary Q v -> legacy ka Q v.
Proof.
 intros K O. apply (proj2 (old_exact _ _ _ K O)).
 intros d D H. assert (PC:paymentChecks ka).
 { exact (lin3x03_pay.every_payments ka K). }
 exact (proj1 (payments_iff ka) PC Q ltac:(unfold clean;lia) d D H).
Qed.
Theorem root_ready ka Q m G a b :
 6<=ka -> 40+16*S Q<=12*ka -> ordinary Q (m,G,a,b) ->
 legal (upperP ka) (lo2K ka) (M2K ka) (due ka Q) (writes ka Q m) /\
 match a with
 | Some _ => merge_test (upperP ka) (D02K ka) (exitPay ka Q m)
 | None=>True end.
Proof.
 intros K H O. pose proof (old_enough _ _ O) as M.
 destruct (root_legacy _ _ _ K O) as [A X].
 split.
 - apply safe_row;[exact K|exact H|exact M|].
   intros j J. destruct (le_dec (first_date ka+j) Q) as [D|D].
   + exact (proj1 (paid_since ka Q j K H D)).
   + apply A;lia.
 - destruct a as [g|];[|exact I].
   destruct (le_dec (first_date ka+m) Q) as [D|D].
   + exact (proj2 (paid_since ka Q m K H D)).
   + apply X;lia.
Qed.
End Line.
End lin3x03_u_e525_root.

Module lin3e525_charge.
Import lin3e20_zone lin3e223_place lin3e41_tow lin3e255_tick lin3e525_tick lin3e525_pass lin3e505_clock lin3e41_cyc lin3h15_base lin3h15_e504_hist
 lin3h15_e504_class lin3h15_e504_update lin3h15_e505_pay lin3h15_e505_step lin3h15_e507_lift lin3h15_e525_root.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.c2K lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e38_k2.kap2K lin3e504_age.aged lin3e9_unit.KR
 lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD lin3e227_relay.balanceAt due.
Section Line.
Context {LINE_ : Line}.
Local Notation rewrite_row := (@lin3h15_e504_update.rewrite_row LINE_).
Local Notation drop_row := (@lin3h15_e504_update.drop_row LINE_).
Local Notation last_out := (@lin3h15_e505_pay.last_out LINE_).
Local Notation choose_move := (@lin3h15_e507_lift.choose_move LINE_).
Local Notation call_send := (@lin3h15_e525_root.call_send LINE_).
Local Notation root_legacy := (@lin3x03_u_e525_root.root_legacy LINE_).
Local Notation root_ready := (@lin3x03_u_e525_root.root_ready LINE_).
Theorem root_tick ka Q v z z' :
 6<=ka -> 40+16*S Q<=12*ka -> ordinary Q v -> fundsAt ka Q v ->
 call ka Q v z z' ->
 fundsAt ka (S Q) (advance ka Q v) /\
 Rise (upperP ka) (due ka Q) (line ka Q v z) (line ka (S Q) (advance ka Q v) z').
Proof.
 intros K H O B C.
 pose proof (old_enough Q _ O) as M.
 split.
 - exact (proj1 (choose_move ka Q v z z' K H M B (root_legacy _ _ _ K O)
       (call_send _ _ _ _ _ C))).
 - destruct v as [[[m G] a] b]. change (m<=Q) in M.
   destruct (root_ready _ _ _ _ _ _ K H O) as [L F].
   assert (W:forall i j k,budgeted (root ka i j k) (due ka Q) (writes ka Q m)).
   { assert (U:4<=upperP ka) by (unfold upperP,Pnx;lia).
     intros i j k. exact (conj (root_ok ka i j k ltac:(lia)) (conj U (lower_tested _ _ _ _ _ U L))). }
   set (rs:=writes ka Q m) in *.
   destruct a as [g|].
   + assert (Y:lastPaid (upperP ka) (due ka Q) rs=exitPay ka Q m)
       by exact (last_out _ _ _ K M).
     destruct b as [gf|];destruct B as (E & B);subst G.
     * destruct C as ((i & j & k & Pay) & A).
       rewrite <-Y in F,Pay,A.
       pose proof (RiseCarry (root ka i j k) (due ka Q) rs g gf z z' (W i j k)
           (conj eq_refl B) F Pay A) as R.
       change (dP (root ka i j k)) with (upperP ka) in R.
       unfold afterCarry in R. rewrite Y in R. unfold rs in R. rewrite drop_row in R by assumption.
       exact R.
     * change (z'=z) in C. subst z'. rewrite <-Y in F.
       pose proof (RiseMerge (root ka 0 0 0) (due ka Q) rs g z (W 0 0 0) (conj eq_refl B) F) as R.
       change (dP (root ka 0 0 0)) with (upperP ka) in R.
       unfold mgS,rs in R. rewrite last_out,drop_row in R by assumption. exact R.
   + change (z'=z) in C. subst z'.
     pose proof (RisePlace (root ka 0 0 0) (due ka Q) rs G b z (W 0 0 0) B) as R.
     change (dP (root ka 0 0 0)) with (upperP ka) in R.
     unfold plS,rs in R. rewrite last_out,rewrite_row in R by assumption. exact R.
Qed.
End Line.
End lin3e525_charge.

Module lin3e525_root.
Local Open Scope nat_scope.
Notation call := (@lin3h15_e525_root.call false).
End lin3e525_root.

Module lin3h15_e525_plan.
Import lin3e374_dates lin3e227_relay lin3h15_base lin3h15_e504_hist lin3h15_e505_step lin3h15_e525_root.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.c2K lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e38_k2.kap2K lin3e504_age.aged lin3e9_unit.KR
 lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD balanceAt.
Section Line.
Context {LINE_ : Line}.
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
Local Notation dated_indices := (@lin3h15_base.dated_indices LINE_).
Fixpoint calls ka Q q v z w z' : Prop :=
 match q with
 | O=>v=w /\ z=z'
 | S p=>exists t, call ka Q v z t /\ calls ka (S Q) p (advance ka Q v) t w z'
 end.
Lemma amount_at ka Q :
 due ka Q=balanceAt ka (20-3*lineOg+8*Q) (3-lineOg+2*Q).
Proof.
 pose proof origin_range as OR_.
 unfold due,remB. destruct (dated_indices Q) as [E F].
 rewrite E,F. f_equal;lia.
Qed.
End Line.
End lin3h15_e525_plan.

Module lin3e525_plan.
Import lin3e502_date lin3e374_dates lin3e227_relay lin3e505_step lin3e525_root lin3e504_hist.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.c2K lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e38_k2.kap2K lin3e504_age.aged lin3e9_unit.KR
 lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD balanceAt.
Fixpoint calls ka Q q v z w z' : Prop :=
 match q with
 | O=>v=w /\ z=z'
 | S p=>exists t, call ka Q v z t /\ calls ka (S Q) p (advance ka Q v) t w z'
 end.
Lemma amount_at ka Q :
 due ka Q=balanceAt ka (20+8*Q) (3+2*Q).
Proof.
 unfold lin3h15_e504_hist.due,lin3h15_base.irr,remB. destruct (dated_indices Q) as [E F].
 rewrite E,F. f_equal;lia.
Qed.
Import lin3e505_clock lin3h15_base lin3h15_e505_step lin3h15_e505_clock lin3h15_e525_depth lin3h15_e525_plan.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Section Line.
Context {LINE_ : Line}.
Local Notation next_ordinary := (@lin3h15_e505_clock.next_ordinary LINE_).
Local Notation root_tick := (@lin3e525_charge.root_tick LINE_).
Theorem generated_bills ka Q q v z w z' :
 6<=ka -> 40+16*(Q+q)<=12*ka -> ordinary Q v -> fundsAt ka Q v ->
 calls ka Q q v z w z' ->
 bills ka Q q (line ka Q v z) (line ka (Q+q) w z') /\
 ordinary (Q+q) w /\ fundsAt ka (Q+q) w.
Proof.
 intros K. revert Q v z. induction q as [|q IH];intros Q v z H O B C.
 - destruct C as [-> ->]. rewrite Nat.add_0_r. exact (conj eq_refl (conj O B)).
 - destruct C as (t & A & U).
   destruct (root_tick ka Q v z t K ltac:(lia) O B A) as [F Step].
   rewrite amount_at in Step.
   replace (Q+S q) with (S Q+q) by lia.
   destruct (IH (S Q) _ t ltac:(lia) (next_ordinary ka Q v O) F U) as [L Y].
   split;[exists (line ka (S Q) (advance ka Q v) t);exact (conj Step L)|exact Y].
Qed.
End Line.
End lin3e525_plan.

Module lin3h16_e507_seq.
Import lin3e9_unit lin3e9_inv lin3e27_merge lin3e223_place lin3e227_upper lin3e38_fin lin3e257_budget lin3e229_test lin3e229_hit lin3e38_sz
 lin3h15_base lin3h15_e504_update lin3h15_e504_band lin3h15_e505_pay lin3h15_e505_step lin3h15_e505_survive lin3h16_e507_bill.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.c2K lin3e38_k2.kap2K lin3e227_relay.balanceAt.
Section Line.
Context {LINE_ : Line}.
Local Notation written_band := (@lin3h15_e504_band.written_band LINE_).
Local Notation mark_out := (@lin3h15_e505_pay.mark_out LINE_).
Local Notation written_exit := (@lin3h15_e505_survive.written_exit LINE_).
Definition fee ka d :=
 let P:=upperP ka in let b:=exitPay ka (2*d+1) (S d) in let c:=exitPay ka (2*d+2) (S d) in
 let G:=Z.to_N ((128*4^Z.of_nat P+1)*b+OGc (S P) (KR P) true) in
 Z.to_N (gz G+4*c-KR P-tollL P).
Lemma exit_positive ka Q j :
 (6<=ka)%nat -> (40+16*S Q<=12*ka)%nat -> (j<=Q)%nat ->
 0<=exitPay ka Q j.
Proof.
 intros K H J. rewrite <-mark_out by exact K.
 pose proof (proj1 (written_band ka (S Q) j K H ltac:(lia))) as B.
 unfold lo2K in B. unfold mark. lia.
Qed.
Theorem fee_hit ka d u :
 (6<=ka)%nat -> (40+16*(2*d+3)<=12*ka)%nat ->
 hitValue (upperP ka) u (Z.of_N (fee ka d))=realHit ka d u.
Proof.
 intros K H. unfold fee. cbv zeta.
 rewrite (priced_gap ka _ _ ltac:(lia)
   (exit_positive ka (2*d+1) (S d) K ltac:(lia) ltac:(lia))
   (exit_positive ka (2*d+2) (S d) K ltac:(lia) ltac:(lia))).
 rewrite hit_closed by (apply regP2;lia).
 rewrite !written_exit by lia. unfold atAge,realHit.
 replace (2*d+1-S d)%nat with d by lia.
 replace (2*d+2-S d)%nat with (S d) by lia.
 replace (2*d+1-d)%nat with (S d) by lia.
 replace (2*d+2-S d)%nat with (S d) by lia. reflexivity.
Qed.
Definition phaseThree ka d G g :=
 advance ka (2*d+2) (advance ka (2*d+1) (S d,G,Some g,None)).
Theorem phase_fee ka d G g :
 exists f, phaseThree ka d G g=((S (S d)),(6*lin3e0_fastphi.LpF (upperP ka))%N,
    Some (fee ka d),Some f).
Proof.
 unfold phaseThree,advance. cbn [localNext]. eexists. reflexivity.
Qed.
End Line.
End lin3h16_e507_seq.

Module lin3h16_e512_turn.
Import lin3e223_place lin3h15_base lin3h15_e505_step lin3h16_e507_seq.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged lin3e257_div.token lin3h15_e504_hist.due fee.
Definition startRow d G : lin3e257_budget.fields := (d,G,None,None).
Section Line.
Context {LINE_ : Line}.
Local Notation phase_fee := (@lin3h16_e507_seq.phase_fee LINE_).
Definition lastRow ka d G :=
 advance ka (2*d+2) (advance ka (2*d+1) (advance ka (2*d) (startRow d G))).
Definition far ka d G :=
 match snd (lastRow ka d G) with Some f=>f | None=>0%N end.
Lemma last_shape ka d G :
 lastRow ka d G=(S (S d),(6*lin3e0_fastphi.LpF (upperP ka))%N,Some (fee ka d),Some (far ka d G)).
Proof.
 assert (B:exists g, advance ka (2*d) (startRow d G)=
    (S d,(6*lin3e0_fastphi.LpF (upperP ka))%N,Some g,None)) by (eexists;reflexivity).
 destruct B as [g E]. unfold far,lastRow. rewrite E.
 destruct (phase_fee ka d (6*lin3e0_fastphi.LpF (upperP ka))%N g) as [f F].
 unfold phaseThree in F. rewrite F. reflexivity.
Qed.
End Line.
End lin3h16_e512_turn.

Module lin3e529_install.
Import Individual62 lin3e20_zone lin3e34_tr lin3e41_tow lin3e280_gap lin3e281_clear.
Local Open Scope nat_scope.
Lemma cleared_runs ds ss r a R P :
 runsZ P (zoneT ds (cleared ds ss r a) []) R=rebuild ds ss r a R.
Proof.
 revert ss r P. induction ds as [|d t IH];intros [|s u] r P;try reflexivity.
 cbn [cleared zoneT rebuild].
 cbn [empty_row lvOf runsZ runsA runsB].
 rewrite IH. reflexivity.
Qed.
End lin3e529_install.

Module lin3e529_amount.
Import lin3e20_zone lin3e276_enter lin3t_round lin3b1_jump lin3r13_psi lin3e16_child lin3e190_merge lin3e230_cost lin3e233_middle lin3e239_cells
 lin3e237_value lin3e257_div lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks price3 token psi p4.
Definition difference P x g gf :=
 price3 P x g/15-Z.of_N (Z.to_N (thirdGap P gf)).
Definition stopValue P x g gf :=
 let q:=S (Pnx P) in
 difference P x g gf-p4 (S q)+4*Z.of_nat q+9.
Definition stopMass P x g gf :=
 Z.to_nat (token P x g-5-difference P x g gf).
Lemma stop_numbers P x g gf u m :
 let q:=S (Pnx P) in let G:=Z.to_N (thirdGap P gf) in
 measured_child P x g u m ->
 atOdd q u G=stopValue P x g gf /\
 mass (FO q t1) u (N.to_nat m) (N.to_nat G)=stopMass P x g gf.
Proof.
 intros q G (_ & A & B). fold q in A.
 assert (D:price3 P x g/15=psi (FO q tE) u).
 { rewrite <-A,Z.mul_comm,Z.div_mul by lia. reflexivity. }
 unfold stopValue,stopMass,difference. fold q G. rewrite D. split;[reflexivity|].
 unfold mass. rewrite <-B,psiO_cells. pose proof (lin3e239_cells.odd_cells q u).
 lia.
Qed.
End lin3e529_amount.

Module lin3e529_send.
Import lin3e20_zone lin3e276_enter lin3e203_ret lin3e359_return lin3e366_train lin3e366_drop lin3e371_row lin3e233_mark lin3r_rules lin3r_round
 lin3t_round lin3b1_jump lin3b2_rle lin3e190_merge lin3e194_cut lin3e230_cost lin3e233_word lin3e246_phase lin3e351_odd lin3e351_mass lin3e529_amount
 lin3e107_cfold lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3e257_div.token lin3r13_psi.psi p4 mass stopMass stopValue thirdGap
 nextD billD.
Definition pricePair P x g gf e :=
 let q:=S (Pnx P) in let p:=e-2 in let I:=stopValue P x g gf in
 (returnD q p I (stopMass P x g gf),billD (sizeD q p) (valueD p I)).
Definition paidOut z h (pr:Z*Z) y f :=
 (p4 (S z)<=Z.of_nat y /\ Z.of_nat y=fst pr /\
  0<=snd pr<=power z /\ Z.of_nat f=Z.of_nat h-snd pr)%Z.
Theorem exact_back P x g gf s m e h r Rt c l :
 let q:=S (Pnx P) in let z:=sizeD q (e-2) in let G:=Z.to_N (thirdGap P gf) in
 scales3 q (e-2) -> stored e h r Rt -> (2*power z<=Z.of_nat h)%Z ->
 measured_child P x g s m ->
 stoppedOdd q (den Rt 0inf) c l s m G ->
 exists y f, paidOut z h (pricePair P x g gf e) y f /\
 c -[tm]->* lin3w_wipe.CHr l [2;y] [Tp] (end_train z f r).
Proof.
 intros q z G Scale Tail Budget Meas (Hit & M & ->).
 set (F:=FO q t1) in *.
 set (U:=offset F s (N.to_nat G)) in *.
 set (j:=stopAt F U) in *. set (a:=remGap F U) in *.
 set (B:=mass F s (N.to_nat m) (N.to_nat G)) in *.
 destruct (odd_exact q j a s G ltac:(destruct Scale;lia) Hit M) as (W & RepW & Cells & Eq).
 destruct (train_return _ _ _ _ _ h Scale M RepW Budget) as ((Range & Cost) & Path).
 unfold stored,trainE in Tail. replace (e-1) with (S (e-2)) in Tail by (destruct Scale;lia).
 rewrite <-Tail,Eq.
 destruct (Path l (B-(cellsFN F j+a)) r) as (y & (Low & Price) & Run).
 rewrite Nat2N.id in Run,Price. eexists. eexists. split;[|exact Run].
 pose proof (fits_stop F s (N.to_nat m) (N.to_nat G) (or_intror eq_refl) (proj1 Meas)) as Fit.
 change (cellsFN F j+a<=B) in Fit.
 cbn [clS firstOdd] in Cells. fold F in Cells.
 rewrite Cells in Price.
 replace (B-(cellsFN F j+a)+cellsFN F j+a) with B in Price by lia.
 destruct (stop_numbers _ _ _ gf _ _ Meas) as [I0 E]. fold q G in I0,E. fold F B in E.
 unfold pricePair. fold q. rewrite <-I0,<-E. exact (conj Low (conj Price (conj Range Cost))).
Qed.
End lin3e529_send.

Module lin3e529_rows.
Import lin3s3_ret lin3e9_inv lin3e9_ret lin3e20_zone lin3e34_tr lin3e41_tow lin3e223_place lin3e257_budget lin3e258_forecast lin3e277_rows
 lin3e279_rows lin3e280_gap lin3e281_clear lin3e203_ret lin3e366_train lin3e371_row lin3e20_asc lin3e529_install lin3e233_mark lin3r_rules lin3r_round
 lin3b2_rle lin3e257_gate lin3e529_send.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt btoks lin3e237_value.price3 lin3e257_div.token lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass
 lin3e529_amount.stopMass lin3e529_amount.stopValue lin3e230_cost.thirdGap lin3e366_drop.nextD lin3e366_drop.billD pricePair paidOut coin forecast
 bigToken outR.
Fixpoint quote (ds:list ldat) (ss:list lst) r e {struct ds} : Z*Z :=
 match ds,ss with
 | d::t,(rs,G,Some g,Some gf)::z =>
    match t with
    | [] => pricePair (dP d) (outR d r (length rs)) g gf e
    | _::_ => quote t z (forecast d r (length rs,G,Some g,Some gf)) e
    end
 | _,_ => (0%Z,0%Z)
 end.
Theorem settle ds ss r s n l e h rear Rt c :
 let z:=sizeD (child_size ds) (e-2) in
 scales3 (child_size ds) (e-2) -> stored e h rear Rt ->
 (2*power z<=Z.of_nat h)%Z ->
 stopped_rows ds ss r s n l Rt c ->
 exists v f Bs,
 paidOut z h (quote ds ss r e) v f /\ ge2 Bs /\
 c -[tm]->* lin3w_wipe.CHr (ls l (btoks Bs)) [2;v] [Tp] (end_train z f rear) /\
 forall R P, gapsR Bs ([S0]^^(v-2) *> den R 0inf)=
 [S0]^^(N.to_nat (bigToken s n-2)) *>
 denZ P (zoneT ds (cleared ds ss r (N.of_nat v)) []) R.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l size Scale Train Funds T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] z];try contradiction.
 destruct T as (Bs & u & m & X & Y & M & T).
 destruct t as [|b t].
 - destruct T as (-> & Stop).
   destruct (exact_back _ _ _ gf _ _ _ _ _ _ _ _ Scale Train Funds M Stop) as (v & f & Cost & Run).
   exists v,f,Bs. refine (conj Cost (conj Y (conj Run _))).
   intros R P. unfold denZ. rewrite cleared_runs.
   replace (v-2) with (N.to_nat (N.of_nat v-2)) by lia.
   exact (restore_row _ _ _ _ _ _ _ _ X).
 - set (row:=(rs,G,Some g,Some gf)) in *.
   set (r':=forecast d r (brief row)).
   destruct (IH z r' u m (ls l (btoks Bs)) Scale Train Funds T) as (v & f & Us & Cost & Ge & Run & A).
   exists v,f,(Us++Bs). split;[exact Cost|].
   split;[apply Forall_app;exact (conj Ge Y)|]. split.
   + rewrite btoks_app,ls_app3. exact Run.
   + intros R P. rewrite lin3e9_ret.gapsR_app,(A R P).
     unfold denZ. rewrite !cleared_runs,(child_coin d r rs G g gf u m M).
     exact (restore_row _ _ _ _ _ _ (coin d r row) (rebuild (b::t) z r' (N.of_nat v) R) X).
Qed.
End lin3e529_rows.

Module lin3e504_update.
Local Open Scope nat_scope.
Notation mark := (@lin3h15_e504_update.mark false).
Notation rewrite_row := (@lin3h15_e504_update.rewrite_row false).
Notation drop_row := (@lin3h15_e504_update.drop_row false).
End lin3e504_update.

Module lin3h15_e504_train.
Import Znumtheory lin3e27_geo lin3e38_k2 lin3e504_age lin3h15_base lin3h15_e504_hist.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K c2K lin3e227_relay.balanceAt.
Section Line.
Context {LINE_ : Line}.
Local Notation due_step := (@lin3h15_e504_hist.due_step LINE_).
Lemma adjacent ka Q j : (6<=ka)%nat -> (S j<Q)%nat ->
 lam2*vL lam2 (kap2K ka) (old ka Q (S j))=
 muL lam2*vL lam2 (kap2K ka) (old ka Q j).
Proof.
 intros K J. unfold old. rewrite !aged_mass,Nat2Z.inj_succ,Z.pow_succ_r by lia.
 replace (Q-S j)%nat with (S (Q-S(S j)))%nat by lia.
 rewrite (due_step ka (Q-S(S j)) K).
 generalize (due ka (Q-S(S j))) (kap2K ka) (muL lam2 ^ Z.of_nat j).
 intros x k b. unfold vL. ring.
Qed.
End Line.
End lin3h15_e504_train.

Module lin3h17_e546_order.
Import lin3e27_geo lin3e38_k2 lin3e504_age lin3e504_band lin3h15_base lin3h15_e504_hist lin3h15_e504_band lin3h15_e504_train.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass lin3e366_drop.nextD
 lin3e366_drop.billD lin3e223_place.bigToken lin3e257_exit.exitR lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e229_hit.hitY
 lin3e229_hit.hitValue lin3e258_forecast.forecast lin3e9_unit.KR kap2K c2K due.
Section Line.
Context {LINE_ : Line}.
Local Notation due_step := (@lin3h15_e504_hist.due_step LINE_).
Local Notation due_band := (@lin3h15_e504_band.due_band LINE_).
Local Notation adjacent := (@lin3h15_e504_train.adjacent LINE_).
Lemma due_floor ka Q : (6<=ka)%nat ->
 due ka 0<=due ka Q /\ 0<=vL lam2 (kap2K ka) (due ka Q).
Proof.
 intro K. induction Q as [|Q [H J]].
 - pose proof (due_band ka 0 K ltac:(lia)) as (_ & _ & V). split;[lia|exact V].
 - rewrite due_step by assumption. unfold vL,lam2 in *. lia.
Qed.
Lemma older_floor ka Q j : (6<=ka)%nat ->
 due ka 0<=old ka Q j /\ 0<=vL lam2 (kap2K ka) (old ka Q j).
Proof.
 intro K. unfold old. destruct (due_floor ka (Q-S j) K) as [X Y].
 pose proof (proj1 (two_rates j)) as D.
 assert (M:vL lam2 (kap2K ka) (due ka (Q-S j))<=
     vL lam2 (kap2K ka) (aged ka j (due ka (Q-S j)))).
 { rewrite aged_mass,<-Z.mul_1_l at 1. apply Z.mul_le_mono_nonneg_r;assumption. }
 unfold vL,lam2 in *. lia.
Qed.
Lemma older_index ka Q j m :
 (6<=ka)%nat -> (j<=m<Q)%nat -> old ka Q j<=old ka Q m.
Proof.
 intros K [L H]. induction L as [|m L IH];[lia|].
 pose proof (adjacent ka Q m K H) as E.
 pose proof (proj2 (older_floor ka Q m K)).
 specialize (IH ltac:(lia)). unfold vL,muL,lam2 in *. lia.
Qed.
Lemma later_index ka Q j :
 (6<=ka)%nat -> (j<Q)%nat -> old ka Q j<=old ka (S Q) j.
Proof.
 intros K H. unfold old.
 assert (L:vL lam2 (kap2K ka) (due ka (Q-S j))<=vL lam2 (kap2K ka) (due ka (S Q-S j))).
 { replace (S Q-S j)%nat with (S (Q-S j)) by lia.
   rewrite due_step by exact K. pose proof (proj2 (due_floor ka (Q-S j) K)).
   unfold vL,lam2 in *. lia. }
 pose proof (Z.mul_le_mono_nonneg_l _ _ (muL lam2^Z.of_nat j)
   ltac:(pose proof (proj1 (two_rates j));lia) L) as E.
 rewrite <-!aged_mass in E. unfold vL,lam2 in E. lia.
Qed.
End Line.
End lin3h17_e546_order.

Module lin3h17_e546_band.
Import lin3e34_tr lin3e223_place lin3e38_fin lin3e257_measured lin3e27_geo lin3e38_k2 lin3e498_band lin3e259_trail lin3h15_base lin3h15_e504_hist
 lin3h15_e504_class lin3h15_e504_band lin3h17_e546_order.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass lin3e366_drop.nextD
 lin3e366_drop.billD bigToken lin3e257_exit.exitR lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e258_forecast.forecast lin3e9_unit.KR kap2K c2K due.
Section Line.
Context {LINE_ : Line}.
Local Notation show_mass := (@lin3h15_e504_hist.show_mass LINE_).
Local Notation written_value := (@lin3h15_e504_hist.written_value LINE_).
Local Notation due_band := (@lin3h15_e504_band.due_band LINE_).
Local Notation older_floor := (@lin3h17_e546_order.older_floor LINE_).
Local Notation older_index := (@lin3h17_e546_order.older_index LINE_).
Local Notation later_index := (@lin3h17_e546_order.later_index LINE_).
Definition fitsLast ka Q m := old ka (S Q) m<=M2K ka.
Lemma basic_band ka Q j :
 (6<=ka)%nat -> old ka Q j<=M2K ka -> highBand ka (old ka Q j).
Proof.
 intros K B. destruct (older_floor ka Q j K) as [L V].
 destruct (due_band ka 0 K ltac:(lia)) as (R & [T _] & _).
 unfold highBand. split;[lia|]. split;[|exact V].
 unfold M2K in B. unfold D02K,upperP in *. lia.
Qed.
Lemma past_band ka Q m :
 (6<=ka)%nat -> (m<=Q)%nat -> fitsLast ka Q m ->
 Forall (highBand ka) (writes ka Q m).
Proof.
 intros K M X. unfold writes. rewrite Forall_map,Forall_forall.
 intros j J. apply in_seq in J. rewrite written_value by lia. apply basic_band;[exact K|].
 eapply Z.le_trans;[exact (later_index ka Q j K ltac:(lia))|].
 eapply Z.le_trans;[exact (older_index ka (S Q) j m K ltac:(lia))|exact X].
Qed.
Lemma current_band ka Q m j :
 (6<=ka)%nat -> (m<=Q)%nat -> fitsLast ka Q m -> (j<=m)%nat ->
 highBand ka (trailAt (lowD ka 3) (due ka (S Q)) j).
Proof.
 intros K M X J. rewrite written_value by lia. apply basic_band;[exact K|].
 eapply Z.le_trans;[exact (older_index ka (S Q) j m K ltac:(lia))|exact X].
Qed.
Theorem cap_last ka Q m : (6<=ka)%nat -> (m<=Q)%nat ->
 (capS lam2 (kap2K ka) (M2K ka) (due ka Q) (writes ka Q m) <-> fitsLast ka Q m).
Proof.
 intros K M. unfold capS,writes,fitsLast. rewrite length_map,length_seq.
 pose proof (show_mass ka (S Q) m K ltac:(lia)) as T.
 replace (S Q-1)%nat with Q in T by lia. rewrite T.
 rewrite <-Z.mul_le_mono_pos_l by (apply Z.pow_pos_nonneg;unfold lam2;lia).
 unfold vL,lam2. lia.
Qed.
End Line.
End lin3h17_e546_band.

Module lin3e546_band.
Local Open Scope nat_scope.
Notation fitsLast := (@lin3h17_e546_band.fitsLast false).
End lin3e546_band.

Module lin3h17_e546_exact.
Import lin3e503_class lin3e503_high lin3h15_base lin3h15_e504_class lin3h15_e505_pay lin3h17_e546_band.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass lin3e366_drop.nextD
 lin3e366_drop.billD lin3e223_place.bigToken lin3e257_exit.exitR lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e229_hit.hitY
 lin3e229_hit.hitValue lin3e258_forecast.forecast lin3e9_unit.KR lin3e38_k2.kap2K lin3e38_k2.c2K lin3h15_e504_hist.due.
Section Line.
Context {LINE_ : Line}.
Local Notation marker_class := (@lin3h15_e504_class.marker_class LINE_).
Local Notation mark_out := (@lin3h15_e505_pay.mark_out LINE_).
Local Notation current_band := (@lin3h17_e546_band.current_band LINE_).
Lemma paid_after ka Q j m : 6<=ka -> m<=Q -> j<=m ->
 fitsLast ka Q m -> first_date ka+j<=Q ->
 exact_high ka (exitPay ka Q j).
Proof.
 intros K M J X D. rewrite <-mark_out by assumption.
 apply class_full;[lia|exact (current_band ka Q m j K M X J)|].
 exact (proj2 (marker_class ka (S Q) j K ltac:(lia)) ltac:(lia)).
Qed.
End Line.
End lin3h17_e546_exact.

Module lin3h17_e546_all.
Import lin3e223_place lin3e503_direct lin3e38_fin lin3e504_band lin3e505_cross lin3h15_base lin3h15_e504_hist lin3h15_e504_class lin3h15_e504_update
 lin3h15_e505_pay lin3h15_e525_root lin3h17_e546_band lin3h17_e546_exact.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass lin3e366_drop.nextD
 lin3e366_drop.billD bigToken lin3e257_exit.exitR lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e258_forecast.forecast lin3e9_unit.KR lin3e38_k2.kap2K lin3e38_k2.c2K due.
Section Line.
Context {LINE_ : Line}.
Local Notation rewrite_row := (@lin3h15_e504_update.rewrite_row LINE_).
Local Notation mark_out := (@lin3h15_e505_pay.mark_out LINE_).
Local Notation past_band := (@lin3h17_e546_band.past_band LINE_).
Local Notation current_band := (@lin3h17_e546_band.current_band LINE_).
Lemma all_marks ka Q m :
 6<=ka -> m<=Q -> fitsLast ka Q m -> canLand ka Q m ->
 legal (upperP ka) (lo2K ka) (M2K ka) (due ka Q) (writes ka Q m).
Proof.
 intros K M X A. split.
 - eapply Forall_impl;[|exact (past_band ka Q m K M X)].
   intros r B. exact (conj (proj1 B) (band_max _ _ B)).
 - rewrite rewrite_row by assumption. unfold writes. rewrite Forall_map,Forall_forall.
   intros j J. apply in_seq in J.
   pose proof (current_band ka Q m j K M X ltac:(lia)) as B.
   split;[exact (conj (proj1 B) (band_max _ _ B))|].
   specialize (A j ltac:(lia)). rewrite <-(mark_out ka Q j K) in A. exact A.
Qed.
End Line.
End lin3h17_e546_all.

Module lin3x03_u_e546_all.
Import lin3e223_place lin3e503_direct lin3e38_fin lin3e505_clock lin3e505_cross lin3h15_base lin3h15_e504_hist lin3h15_e504_class lin3h15_e505_pay
 lin3h17_e546_band lin3h17_e546_exact lin3h17_e546_all.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass lin3e366_drop.nextD
 lin3e366_drop.billD bigToken lin3e257_exit.exitR lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e258_forecast.forecast lin3e9_unit.KR lin3e38_k2.kap2K lin3e38_k2.c2K due.
Section Line.
Context {LINE_ : Line}.
Local Notation root_legacy := (@lin3x03_u_e525_root.root_legacy LINE_).
Local Notation paid_after := (@lin3h17_e546_exact.paid_after LINE_).
Theorem all_dates ka Q m G a b :
 6<=ka -> fitsLast ka Q m -> ordinary Q (m,G,a,b) ->
 legal (upperP ka) (lo2K ka) (M2K ka) (due ka Q) (writes ka Q m) /\
 match a with
 | Some _=>merge_test (upperP ka) (D02K ka) (exitPay ka Q m)
 | None=>True end.
Proof.
 intros K H O. pose proof (old_enough _ _ O) as M. change (m<=Q) in M.
 destruct (root_legacy _ _ _ K O) as [A X].
 split.
 - apply all_marks;[exact K|exact M|exact H|].
   intros j J. destruct (le_dec (first_date ka+j) Q) as [D|D].
   + exact (proj1 (paid_after ka Q j m K M J H D)).
   + apply A;lia.
 - destruct a as [g|];[|exact I].
   destruct (le_dec (first_date ka+m) Q) as [D|D].
   + exact (proj2 (paid_after ka Q m m K M (le_n _) H D)).
   + apply X;lia.
Qed.
End Line.
End lin3x03_u_e546_all.

Module lin3h17_e546_gate.
Import lin3e34_tr lin3e38_fin lin3e259_index lin3e27_geo lin3e38_k2 lin3h15_base lin3h15_e504_hist lin3h15_e504_class lin3h17_e546_band.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass lin3e366_drop.nextD
 lin3e366_drop.billD lin3e223_place.bigToken lin3e257_exit.exitR lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e229_hit.hitY
 lin3e229_hit.hitValue lin3e258_forecast.forecast lin3e9_unit.KR kap2K c2K due.
Section Line.
Context {LINE_ : Line}.
Local Notation due_mass := (@lin3h15_e504_hist.due_mass LINE_).
Local Notation cap_last := (@lin3h17_e546_band.cap_last LINE_).
Definition rootLimit ka Q :=
 let m:=markerAt 2 Q in let V:=vL lam2 (kap2K ka) in
 (muL lam2^Z.of_nat m * (lam2^Z.of_nat Q * V (due ka 0))
     <= lam2^Z.of_nat m * V (M2K ka))%Z.
Theorem limit_iff ka Q : 6<=ka ->
 (rootLimit ka Q <-> fitsLast ka Q (markerAt 2 Q)).
Proof.
 intro K. assert (M:markerAt 2 Q<=Q) by
   (unfold markerAt;pose proof (Nat.Div0.mul_div_le (Q+1) 2);lia).
 rewrite <-(cap_last _ _ _ K M).
 unfold capS,writes. rewrite length_map,length_seq.
 pose proof (due_mass ka Q 0 K) as E. rewrite Nat.add_0_r in E. rewrite E.
 reflexivity.
Qed.
End Line.
End lin3h17_e546_gate.

Module lin3e507_seq.
Local Open Scope nat_scope.
Notation fee := (@lin3h16_e507_seq.fee false).
End lin3e507_seq.

Module lin3h17_e528_scale.
Import lin3h15_base lin3h15_e525_plan.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.c2K lin3e38_k2.kap2K lin3e504_age.aged lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD
 lin3e257_div.token lin3e257_div.bill lin3e9_unit.KR lin3e229_hit.hitValue lin3e237_value.price3 lin3e9_inv.btoks lin3e222_child.afterChild
 lin3e230_cost.thirdGap lin3e203_ret.power lin3e257_exit.exitR lin3e227_relay.balanceAt lin3h15_e504_hist.due.
Section Line.
Context {LINE_ : Line}.
Lemma append_calls ka p q Q v z w t a b :
 calls ka Q p v z w t -> calls ka (Q+p) q w t a b ->
 calls ka Q (p+q) v z a b.
Proof.
 revert Q v z. induction p as [|p IH];intros Q v z.
 - intros [-> ->]. rewrite Nat.add_0_r. auto.
 - intros (x & A & L) T. exists x. split;[exact A|].
   apply IH;[exact L|]. replace (S Q+p) with (Q+S p) by lia. exact T.
Qed.
End Line.
End lin3h17_e528_scale.

Module lin3h09_down.
Import lin3e17_val lin3e116_abs lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3c3_marker lin3e82_word lin3e107_cfold
 lin3e190_merge lin3e213_contact lin3e38_lvk lin3e82_tok lin3e213_train lin3e9_inv lin3m2_ahalf lin3e232_odd lin3e234_fall lin3e233_pass lin3e233_end
 lin3e233_mark lin3e233_train lin3e233_middle lin3e93_sweep.
Local Open Scope nat_scope.
Definition paidG p := Z.to_nat (p4 p).
Lemma paidG_eq p : Z.of_nat (paidG p)=p4 p.
Proof. unfold paidG. rewrite Z2Nat.id;[reflexivity|pose proof (four_pos p);lia]. Qed.
Definition evenValueG q p I b := (-32*train3 p I-48+128*p4 (z3 q p)-Z.of_nat b)%Z.
Lemma room_any q p I b W Z v :
 let f:=3+z3 q p in let V:=evenValueG q p I b in let g:=N.to_nat Z+(b-paidG p) in
 scales3 q p -> middle q I -> (16*p4 f<=Z.of_nat b)%Z ->
 Rep (after3 q p I (paidG p)) W Z ->
 data KE [] f V (full KE [] W v g) W v g /\
 (8*p4 f<=base f-V-Z.of_nat (cOv f))%Z.
Proof.
 intros f V g A M H (X & L & _ & E).
 destruct (train3_range q p I A M) as (_ & B & J).
 destruct (end3_price q p A) as (_ & D).
 set (z:=z3 q p) in *.
 change (length W=f) in L.
 change (Eh [] W=(-32*train3 p I-48+128*p4 z-Z.of_nat (paidG p)+Z.of_N Z)%Z) in E.
 unfold Eh in E. change (hv []) with 0%Z in E. rewrite Z.mul_0_l,Z.sub_0_r in E.
 assert (F:f=S (S (S z))) by reflexivity.
 assert (K:5<=z) by (unfold z,z3;destruct A;lia).
 pose proof (lin3e38_lvk.p4_lin z K) as T. rewrite <-p4_eq in T.
 pose proof (paidG_eq p) as U.
 assert (R:(p4 f=64*p4 z)%Z) by (rewrite F,!fourS;lia).
 pose proof (base_range f) as C. pose proof (proj1 (cOv_spec f)) as O.
 unfold evenValueG in V. fold z in V.
 split.
 - split;[exact X|]. split;[reflexivity|]. split;[exact L|].
   split;[unfold room,g;lia|]. split;[unfold g,V;lia|reflexivity].
 - unfold V. lia.
Qed.
Definition evenRemainG q p I b :=
 Z.to_nat (base (3+z3 q p)-evenValueG q p I b-Z.of_nat (cOv (3+z3 q p))).
Theorem down_any q p I b W Z v :
 let f:=3+z3 q p in
 let V:=evenValueG q p I b in let g:=N.to_nat Z+(b-paidG p) in
 let B:=full KE [] W v g in let t:=evenRemainG q p I b in
 scales3 q p -> middle q I -> (16*p4 f<=Z.of_nat b)%Z -> Rep (after3 q p I (paidG p)) W Z ->
 forall l Bs r, exists a, (2<=a)%N /\ (8*p4 f<=Z.of_nat t)%Z /\
 (Z.of_N a=5+Z.of_nat B+V+lin3e190_merge.bias [] f tE)%Z /\
 cfgS (after3 q p I (paidG p)) W (ls l (btoks Bs)) v ([S0]^^(N.to_nat Z) *> [S0]^^(b-paidG p) *> r)
 -[tm]->+ overflow3 l Bs f a t r.
Proof.
 intros f V g B t Sc M H R l Bs r.
 destruct (room_any q p I b W Z v Sc M H R) as (D & A). fold f V g B in D,A.
 destruct (discard KE [] f V B W v g (ls l (btoks Bs)) r ltac:(discriminate) D)
  as (s & m & h & _ & J & Y & U & Run).
 pose proof (four_pos f).
 destruct (even_fall f s m h V B J Y U ltac:(lia)) as (X & L & T).
 eexists. split;[exact L|]. split.
 - unfold t,evenRemainG. fold f V. lia.
 - split;[exact X|]. rewrite <-zsplit.
   exact (evstep_progress_trans _ _ _ _ Run (T l Bs r)).
Qed.
Import lin3r_round lin3e82_word lin3e213_contact lin3e82_tok lin3e9_inv lin3e233_word lin3e51_sweepv lin3e93_sweep.
Lemma tail_any p b r : mk6 *> lin3e197_span.behind (S (S p)) b r=objsV [lastObj p b] r.
Proof.
 unfold lin3e197_span.behind,lastObj.
 replace (S (S p)-1) with (S p) by lia.
 rewrite dts_train by lia.
 cbn [objsV]. rewrite (dtsN_S (S p)). cbn [map trainR].
 rewrite lin3e0_fastphi.LpF_eq,LpN_eq,Nat2N.id.
 replace (N.to_nat (6*N.of_nat (Lp (S p)))) with (6*Lp (S p)) by lia.
 reflexivity.
Qed.
Theorem pass_any p b q s G j h :
 let I:=atOdd q s G in
 scales3 q p -> middle q I -> oddHit q j h (shortOdd q s G) ->
 (p4 p<=Z.of_nat b)%Z ->
 forall l m r, exists dst,
 scene (FO q t1) j l m h (mk6 *> lin3e197_span.behind (S (S p)) b r) -[tm]->* dst /\
 afterTrain q p I l b r dst /\
 exists W Z u X,
 Rep (firstOdd q I) X (N.of_nat h) /\ Rep (after3 q p I b) W Z /\
 dst=cfgS (after3 q p I b) W l u ([S0]^^(N.to_nat Z) *> r) /\
 u+clS (after3 q p I b) W+N.to_nat Z=m+clS (firstOdd q I) X+h+olen1 (lastObj p b).
Proof.
 intros I A M H B l m r.
 destruct (odd_word q j h s G ltac:(destruct A;lia) H M) as (X & R & C).
 destruct (vobjXC_ok _ _ _ (end3 q p I b A M B) X _ R l m r)
   as (W & Z & u & Y & Run & T).
 rewrite Nat2N.id in Run,T. rewrite C,tail_any.
 eexists. split;[exact Run|]. split.
 - exists W,Z,u. exact (conj Y eq_refl).
 - exists W,Z,u,X. exact (conj R (conj Y (conj eq_refl T))).
Qed.
End lin3h09_down.

Module lin3h10_exit.
Import Individual62 lin3e233_end lin3e233_word lin3e107_cfold lin3e194_cut lin3e190_merge lin3e246_phase lin3e213_contact lin3m2_ahalf lin3e257_gate
 lin3b1_jump lin3e9_inv lin3e257_budget lin3e258_forecast lin3e276_trail lin3e276_enter lin3e277_rows lin3e20_asc lin3e230_cost lin3r_rules
 lin3e41_tow lin3e20_zone lin3e279_rows lin3e197_span lin3b2_rle lin3c3_marker lin3r_round lin3t_round lin3e233_middle lin3e233_pass lin3e233_train
 lin3e233_mark lin3e213_train lin3e38_lvk lin3h09_down lin3e93_sweep.
Local Open Scope nat_scope.
Definition after_any q p b v dst l s m G :=
 let I:=atOdd q s G in
 let F:=FO q t1 in let U:=offset F s (N.to_nat G) in let j:=stopAt F U in let h:=remGap F U in
 let B:=mass F s (N.to_nat m) (N.to_nat G) in
 lin3e233_middle.middle q I /\
 afterTrain q p I l b v dst /\
 exists W Z u X,
 Rep (lin3e233_word.firstOdd q I) X (N.of_nat h) /\ Rep (lin3e233_end.after3 q p I b) W Z /\
 dst=cfgS (lin3e233_end.after3 q p I b) W l u ([S0]^^(N.to_nat Z) *> v) /\
 u+clS (lin3e233_end.after3 q p I b) W+N.to_nat Z=(B-(cellsFN F j+h))+clS (lin3e233_word.firstOdd q I) X+h+olen1 (lastObj p b).
Theorem odd_any q p b v Rt c l s m G :
 scales3 q p -> (p4 p<=Z.of_nat b)%Z ->
 mk6 *> lin3e197_span.behind (S (S p)) b v=den Rt 0inf ->
 stoppedOdd q (den Rt 0inf) c l s m G ->
 exists dst, c -[tm]->* dst /\ after_any q p b v dst l s m G.
Proof.
 intros A B E (H & M & ->). rewrite <-E.
 match goal with |- context [scene _ ?j ?l ?m ?h _] =>
   destruct (pass_any p b q s G j h A M H B l m v) as (dst & Run & Aft & Acc) end.
 exists dst. split;[exact Run|]. exact (conj M (conj Aft Acc)).
Qed.
Fixpoint crossed_any ds ss r s n l p b v0 dst {struct ds} : Prop :=
 match ds,ss with
 | d::tail,(rs,G,Some g,Some gf)::t=>
    let P:=dP d in let x:=outR d r (length rs) in
    let v:fields:=(length rs,G,Some g,Some gf) in
    exists Bs u m,
    left_labels P rs r s n Bs /\ ge2 Bs /\ measured_child P x g u m /\
    match tail with
    | []=>t=[] /\ after_any (S (Pnx P)) p b v0 dst
                        (ls l (btoks Bs)) u m (Z.to_N (thirdGap P gf))
    | _::_=>crossed_any tail t (forecast d r v) u m (ls l (btoks Bs)) p b v0 dst
    end
 | _,_=>False
 end.
Lemma spend_any q p I b : scales3 q p -> lin3e233_middle.middle q I -> evenRemainG q p I b<=b.
Proof.
 intros F M.
 pose proof (proj2 (proj2 (train3_range _ _ _ F M))) as A.
 set (z:=z3 q p) in *.
 pose proof (lin3e38_lvk.p4_lin z ltac:(unfold z,z3;destruct F;lia)) as J.
 rewrite <-p4_eq in J. pose proof (base_range (3+z)).
 cbv zeta in A. unfold evenRemainG,evenValueG. fold z. assert (2<=z) by (unfold z,z3;lia). lia.
Qed.
Lemma reserve_any q p I b : scales3 q p -> lin3e233_middle.middle q I ->
 (Z.of_nat b-8*p4 (3+z3 q p)<=Z.of_nat (evenRemainG q p I b))%Z.
Proof.
 intros F M.
 pose proof (proj1 (proj2 (train3_range _ _ _ F M))) as A.
 set (z:=z3 q p) in *.
 pose proof (base_range (3+z)) as C.
 pose proof (proj1 (cOv_spec (3+z))) as O.
 assert (Y:(p4 (3+z)=64*p4 z)%Z).
 { change (p4 (S (S (S z)))=64*p4 z)%Z. rewrite !fourS. lia. }
 pose proof (lin3e38_lvk.p4_lin (3+z) ltac:(unfold z,z3;lia)) as J. rewrite <-p4_eq in J.
 pose proof (four_pos z).
 cbv zeta in A. unfold evenRemainG,evenValueG. fold z. lia.
Qed.
Definition exitBoundG f b a t :=
 (p4 f<=4*Z.of_N (a-2))%Z /\ t<=b /\ (Z.of_nat b-8*p4 f<=Z.of_nat t)%Z.
Local Opaque after_any stoppedOdd left_labels measured_child thirdGap.
Theorem rows_any ds ss r s n l Rt p b v c :
 scales3 (child_size ds) p -> (p4 p<=Z.of_nat b)%Z ->
 mk6 *> lin3e197_span.behind (S (S p)) b v=den Rt 0inf ->
 stopped_rows ds ss r s n l Rt c ->
 exists dst, c -[tm]->* dst /\ crossed_any ds ss r s n l p b v dst.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l H B E T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] u];try contradiction.
 destruct T as (Bs & a & m & X & Y & Z0 & T).
 destruct t as [|e t].
 - destruct T as (-> & T).
   destruct (odd_any (S (Pnx (dP d))) p b v Rt c _ _ _ _ H B E T) as (dst & Path & Sent).
   exists dst. split;[exact Path|]. exists Bs,a,m.
   exact (conj X (conj Y (conj Z0 (conj eq_refl Sent)))).
 - destruct (IH u _ _ _ _ H B E T) as (dst & Path & Sent).
   exists dst. split;[exact Path|]. exists Bs,a,m.
   exact (conj X (conj Y (conj Z0 Sent))).
Qed.
End lin3h10_exit.
