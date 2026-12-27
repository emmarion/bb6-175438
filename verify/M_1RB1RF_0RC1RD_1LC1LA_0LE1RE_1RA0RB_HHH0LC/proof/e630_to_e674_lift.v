(* 4 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import e110_to_h08_path e17_to_f74_low e184_to_e227_upper e213_to_e220_choice e221_to_e613_wide e224_to_e483_uniform e232_to_e493_land
 e239_to_e506_start e246_to_i25_sizes e27_to_e38_up e343_to_e695_law e39_to_w08_pow e409_to_h50_bridge e426_to_f44_endv e437_to_e566_core
 e491_to_e706_join e522_to_e566_weight e536_to_e564_small e558_to_h89_step e570_to_e617_path e84_to_zq_form.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e630_band.
Import lin3e20_zone lin3e213_train lin3e214_end lin3e229_hit lin3e230_cost lin3e274_return lin3e288_reserve lin3e297_interval lin3e297_threshold
 lin3e299_loose lin3e42_fast lin3e525_tick lin3e536_flow lin3e630_loss lin3e626_kind lin3e216_room lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque thirdGap lin3e257_div.bill lin3e227_upper.tollL save.
Lemma direct_seed P p v a b x g :
 let C:=Pnx P in let q:=S C in let gf:=save P (N.of_nat v) a b in
 RegA P -> (20<=p)%nat -> (p+6<=q)%nat -> payBand p q v ->
 0<=a -> 4*a<=4^Z.of_nat P -> 0<=b -> 4*b<=4^Z.of_nat P ->
 0<=hitValue P x (Z.of_N g) -> 2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2) ->
 p4 q<=2*thirdGap P gf /\ narrowSeed C (further P x g gf).
Proof.
 intros C q gf R L U [Y B] A J D T H V.
 assert (W:64*p4 q<=p4 (p+q)).
 { pose proof (compare_p4 (3+q) (p+q) ltac:(lia)) as F.
   rewrite p4plus in F. change (p4 3) with 64 in F. exact F. }
 assert (M:65536*p4 (p+q)<=p4 (PEof C)).
 { pose proof (compare_p4 (8+(p+q)) (PEof C) ltac:(unfold PEof;lia)) as F.
   rewrite p4plus in F. change (p4 8) with 65536 in F. exact F. }
 pose proof (four_pos q).
 pose proof (strict_loss P (N.of_nat v) a b R ltac:(lia) A J D T) as Z0.
 fold gf in Z0. rewrite p4plus in Z0.
 pose proof (lin3e274_return.next_scale P) as E. fold C q in E.
 pose proof (bill_interval _ _ _ R H V) as F. fold C q in F.
 pose proof (toll_room C (proj2 (proj2 R))) as S0. fold q in S0.
 pose proof (proj2 (costs_positive C (proj2 (proj2 R)))) as K.
 unfold further,narrowSeed. lia.
Qed.
End lin3e630_band.

Module lin3e630_seed.
Import lin3e570_slots lin3e41_tow lin3e525_tick lin3e570_row lin3e583_lift lin3e20_zone lin3e42_fast lin3e570_lift lin3e582_flow lin3e583_pass
 lin3e630_band lin3e630_odd lin3e626_kind lin3e572_start lin3e572_nine lin3e572_short lin3e536_flow lin3e536_block lin3e306_gap lin3e582_route
 lin3e213_train.
Local Opaque rowIn rowPrice feeAt sentAt keptAt.
Definition fourFund d r h :=
 (forall i,h<=i<h+4 -> rowFund d r i) /\
 route (dP d) (rowPrice d r (h+3)) (feeAt d r h).
Lemma payment_gate d r h v p :
 let P:=dP d in let q:=S (Pnx P) in
 RegA P -> 20<=p -> p+6<=q -> payBand p q v -> fourFund d r h ->
 routeGate d r h (N.of_nat v) /\ narrowSeed (Pnx P) (sentAt d r h (N.of_nat v)).
Proof.
 intros P q R L U B [F T].
 destruct (price_cap d r h (F h ltac:(lia))) as [A J].
 destruct (price_cap d r (S h) (F (S h) ltac:(lia))) as [C D].
 destruct (direct_seed P p v _ _ _ _ R L U B A J C D (proj1 T) (proj1 (proj2 T))) as [G N].
 split;[|exact N]. split;[exact F|]. split;[exact T|].
 unfold savedAt in *. pose proof (four_pos q). unfold q,P in *. lia.
Qed.
Theorem paid_block d r h v p z :
 let P:=dP d in let C:=Pnx P in let q:=S C in let u:=sentAt d r h (N.of_nat v) in
 RegA P -> RegA C -> 20<=p -> p+6<=q -> payBand p q v -> fourFund d r h ->
 h mod 2=1 -> emptySlots d r h (N.of_nat v) z [] ->
 exists w, routeActions P (rowIn d r) h 4 false 0 z false 0 w /\
 emptySlots d r (h+4) (keptAt d r h) w (singleton C u) /\
 narrowSeed C u /\ short_gap C u /\ (forall x t, ~Rise C x (singleton C u) t).
Proof.
 intros P C q u R RC L U B F H E.
 destruct (payment_gate d r h v p R L U B F) as [G N].
 destruct (odd_four d r h _ z false 0 [] false 0 _ R H G E
   (include_action _ _ _ _ _ _ _ _ (new_single P 0 u R N))) as (w & M & D).
 exists w. split;[exact M|]. split;[exact D|]. split;[exact N|]. split.
 - change (narrowSeed C u) in N. unfold short_gap,narrowSeed in *. lia.
 - intros x t. exact (no_upper_merge C u x t RC N).
Qed.
End lin3e630_seed.

Module lin3e674_pass.
Import lin3e20_zone lin3e230_cost lin3e274_return lin3e288_class lin3e34_tr lin3e41_tow lin3e42_fast lin3e525_tick lin3e526_scan lin3e551_read
 lin3e552_scan lin3e558_quiet lin3e561_cash lin3e565_pass lin3e570_lift lin3e570_quiet lin3e570_row lin3e570_slots lin3e582_flow lin3e582_route
 lin3e582_tick lin3e583_lift lin3e583_pass lin3e630_odd lin3e672_lean lin3e673_carry.
Lemma walk_transfer d r rs x g gf Rt Tail t v :
 let P:=dP d in RegA P -> scanned d r rs -> lastPaid P r rs=x ->
 (4100<=g)%N -> route P x g -> (0<=thirdGap P gf)%Z ->
 walks (Pnx P) (further P x g gf) t Rt v Tail ->
 exists w m,walks P r (lvOf P (rs,sixGap P,Some g,Some gf)::t) Rt w Tail /\
 stocked P (dM d) w /\ visible w=(m,returnGap P x g,None,None) /\ List.tl w=v /\
 observed P r (lvOf P (rs,sixGap P,Some g,Some gf)::t) w.
Proof.
 intros P R B <- F L A V.
 pose proof (max_width d (proj1 (proj1 B))) as M.
 pose proof (credited _ _ _ (proj1 B)) as J.
 pose proof (return_reserve P (dM d) (lastPaid P r rs) g R M J (proj1 (proj2 L))) as Z0.
 assert (D:reserved d (lastPaid P r rs) g gf) by exact (conj L (conj A Z0)).
 exists (lvOf P (afterCarry P r rs g)::v). eexists.
 split.
 { unfold P in L. rewrite (proj2 (proj2 B)) in L. exact (parent_walk d r rs _ g gf _ _ _ _ (conj B (conj (conj eq_refl F) (conj L A))) V). }
 split;[exact (route_stock d r rs g gf v D)|].
 unfold afterCarry. rewrite visible_row. split;[reflexivity|]. split;[reflexivity|].
 eapply keeping;[reflexivity|exact (proj1 B)].
Qed.
Theorem walk_four d r h G z Rt Tail t v :
 RegA (dP d) -> h mod 2=1 -> routeGate d r h G -> emptySlots d r h G z t ->
 walks (Pnx (dP d)) (sentAt d r h G) t Rt v Tail ->
 exists w s,routeActions (dP d) (rowIn d r) h 3 false 0 z false 0 s /\
   walks (dP d) (rowIn d r (h+3)) s Rt w Tail /\ List.tl w=v /\
   emptySlots d r (h+4) (keptAt d r h) w v.
Proof.
 intros R H (F & L & B) (A & E & T) V.
 destruct (row_three d r h G z false 0 (fun u U=>F u ltac:(lia)) A E) as (s & W & J & Y & D).
 rewrite (odd_slots d r h G H) in D.
 pose proof (row_view _ _ _ _ _ _ _ J D) as Z0. rewrite Y,T in Z0.
 assert (C:(4100<=feeAt d r h)%N).
 { pose proof (proj2 J) as O. rewrite Z0 in O. apply read_stock in O. exact (proj2 O). }
 pose proof (row_slots_paid d r (h+3) (F (h+3) ltac:(lia))) as Q.
 pose proof (proj1 (proj2 (proj1 (proj1 Q)))) as M.
 destruct (walk_transfer d _ _ _ _ _ Rt Tail t v R Q (proj1 (price_position d r (h+3) M))
    C L B V) as (w & m & U & K & P & X & O1).
 rewrite <-Z0 in U,O1. exists w,s.
 split;[exact (route_include _ _ _ _ _ _ _ _ _ _ W)|]. split;[exact U|]. split;[exact X|].
 replace (h+4) with (S (h+3)) by lia.
 pose proof (hold_row _ _ _ _ _ M J O1 K) as I0.
 exact (conj I0 (conj (row_clock _ _ _ _ _ I0 (ex_intro _ m P)) X)).
Qed.
End lin3e674_pass.

Module lin3e674_lift.
Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e565_seed lin3e566_core lin3e566_stream lin3e570_block lin3e570_chain lin3e570_ready lin3e570_row
 lin3e583_block lin3e583_chain lin3e583_pass lin3e617_path lin3e672_lean lin3e674_pass.
Lemma walking_parent d r h z Rt Tail t v :
 RegA (dP d) -> (forall l,l<=S h -> routePaid d r l) -> overRow d r h z t ->
 walks (Pnx (dP d)) (childClock d r h) t Rt v Tail ->
 exists s w,routeActions (dP d) (rowIn d r) (thirdDate h) 3 false 0 z false 0 s /\
   walks (dP d) (rowIn d r (thirdDate h+3)) s Rt w Tail /\
   overRow d r (S h) w v.
Proof.
 intros R F T V. unfold overRow in T |- *.
 replace (thirdDate (S h)) with (thirdDate h+4) by (unfold thirdDate;lia).
 replace (thirdDate h) with (localDate (S h)) in * by (unfold thirdDate,localDate;lia).
 rewrite <-(route_sent d r h R F) in V.
 destruct (walk_four d r (localDate (S h)) (rowGap d r h) z Rt Tail t v R
   ltac:(unfold localDate;symmetry;apply (Nat.mod_unique _ _ (4+2*h));lia)
   (route_gate d r h R (F h ltac:(lia)) (F (S h) ltac:(lia))) T V) as (w & s & A & B & E & O).
 rewrite <-kept_gap by exact (proj1 (proj2 (route_lv _ _ _ (F h ltac:(lia))))).
 exists s,w. auto.
Qed.
Definition toWalk P f j h z Rt w Tail :=
 exists q s,j+q=h /\ routeActions P f j q false 0 z false 0 s /\
   walks P (f h) s Rt w Tail.
Theorem walking_lift ds P f z C g j t :
 callers ds P f z C g j t -> forall Rt v Tail,
 due ds (S j) -> walks C (g j) t Rt v Tail ->
 exists h w,S h=clockAt ds (S j) /\
  toWalk P f (clockAt ds j) h z Rt w Tail /\
  callers ds P f w C g (S j) v.
Proof.
 intro A. induction A as [P f j t|d r xs z w C g j t R O X IH];intros Rt v Tail D U.
 - exists j,v. split;[reflexivity|]. split;[|constructor].
   exists 0,t. split;[apply Nat.add_0_r|]. split;[repeat split|exact U].
 - destruct D as [L B].
   destruct (IH Rt v Tail B U) as (h & y & E & (q & s & Eq & Run & Step) & Y).
   rewrite <-E in L. subst h.
   destruct (route_chain d r (clockAt xs j) q z w false 0 false 0 s R
     (fun i I=>L i (le_S _ _ I)) O Run) as (a & First & Slots).
   destruct (walking_parent _ _ _ _ _ _ _ _ R L Slots Step) as (b & c & V & W & T).
   exists (thirdDate (clockAt xs j+q)+3),c.
   split;[cbn [clockAt];rewrite <-E;unfold thirdDate;lia|].
   split.
   + exists (4*q+3),b. split;[cbn [clockAt];unfold thirdDate;lia|]. split;[|exact W].
     refine (route_join _ _ _ (4*q) 3 _ _ _ _ _ _ _ _ _ First _).
     replace (thirdDate (clockAt xs j)+4*q) with (thirdDate (clockAt xs j+q)) by (unfold thirdDate;lia).
     exact V.
   + apply (oneCaller _ _ _ _ y _ _ _ _ R);[rewrite <-E;exact T|exact Y].
Qed.
End lin3e674_lift.
