(* 39 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c2_to_c9_glue d0_to_e12_ret d31_to_e16_pi e103_to_xv8_ftr e106_to_e194_cut
 e110_to_h08_path e126_to_e402_gate e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e208_to_e371_end e213_to_e220_choice e221_to_e613_wide
 e224_to_e483_uniform e227_to_e335_child e227_to_e610_mature e229_to_e233_mark e229_to_e302_slope e229_to_e549_four e22_to_e55_even e232_to_e493_land
 e234_to_h08_back e235_to_e538_residue e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e249_end_to_fall e252_to_e391_range e264_to_e297_weight
 e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e292_account_to_send e30_to_e40_chk e313_to_e593_input e343_to_e695_law e38_to_e579_speed
 e39_to_e523_paid e39_to_w08_pow e437_to_e566_core e491_to_e706_join e499_to_e512_hit e522_to_e566_weight e52_to_e53_q3 e536_to_e564_small
 e544_to_h24_row e547_to_h17_limit e549_to_i12_two e565_to_exv_law e570_to_e617_path e577_to_h36_gate e610_to_h07_all e74_to_e196_spill e82_to_e90_run
 e84_to_zq_form e93_to_e612_life m1_to_m2_reent.
From L3 Require lin3h40_route.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e558_pass.
Import List lin3e41_tow lin3e257_div lin3e525_tick lin3e257_gate lin3e34_tr lin3e558_quiet.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lastPaid token lin3h15_e505_pay.exitPay outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
Lemma carry_stock d r rs g gf w :
 enough d (lastPaid (dP d) r rs) g gf ->
 stocked (dP d) (dM d) (lvOf (dP d) (afterCarry (dP d) r rs g)::w).
Proof.
 intros (_ & _ & H & J). apply give_stock.
 change (B0of (dP d) (dM d)<=Z.of_N
   (Z.to_N (token (dP d) (lastPaid (dP d) r rs) g)-2))%Z. lia.
Qed.
End lin3e558_pass.

Module lin3e558_root.
Import List lin3e257_exit lin3e41_tow lin3e257_gate lin3e255_tick lin3e257_measured lin3e505_pay lin3e525_plan lin3e540_touch lin3e504_hist.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent exitR.
Lemma root_out ka Q i h k m :
 exitPay ka Q m=outR (root ka i h k) (atDate ka Q) m.
Proof. unfold atDate,lin3h15_e505_pay.exitPay. rewrite <-amount_at. unfold outR.
 refine (f_equal2 (fun l c=>exitR l c (due ka Q) m)
  (_:dlam (lowD ka 3)=dlam (root ka i h k))
  (_:dkap (lowD ka 3)=dkap (root ka i h k)));reflexivity. Qed.
Local Opaque lin3h15_e505_pay.exitPay outR.
End lin3e558_root.

Module lin3e561_visit.
Import lin3e227_relay lin3e540_touch.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
Lemma same_request k Q :
 atDate k Q=lin3e227_relay.balanceAt k (20+8*Q) (3+2*Q).
Proof. unfold atDate. reflexivity. Qed.
End lin3e561_visit.

Module lin3e577_path.
Import List lin3e577_action.
Fixpoint wideActions P (f:nat->Z) u q a p z b e w : Prop :=
 match q with
 | 0=>a=b /\ p=e /\ z=w
 | S l=>exists h i v, wideAt P (f u) a p z h i v /\
      wideActions P f (S u) l h i v b e w
 end.
End lin3e577_path.

Module lin3e578_idle.
Import List lin3e525_tick lin3e255_tick lin3e257_measured lin3e546_gate lin3e546_cut lin3e223_place lin3e540_touch lin3e551_read lin3e551_path
 lin3e544_head lin3e257_forget lin3e558_quiet lin3e558_idle lin3e558_action lin3e544_move lin3e551_stamp lin3e577_path.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K atR moveR lin3h15_e504_hist.due lin3h15_e505_pay.exitPay lin3e257_div.token
 lastPaid.
Local Transparent lin3e257_exit.exitR.
Lemma idle_head ka Q z :
 6<=ka -> rootShape ka Q z -> rootLimit ka Q -> Q mod 4<>3 -> rootStock ka z ->
 exists w, Rise (upperP ka) (atDate ka Q) z w /\ rootStock ka w /\ tl w=tl z.
Proof.
 intros K R L N H.
 pose proof R as (rs & G & a & f & t & Y & _). subst z.
 pose proof (proj1 (proj2 (read_root _ _ _ _ _ _ _ R))) as P.
 destruct (proj2 (exact_payments _ _ _ _ _ _ _ K R) L) as [B F].
 apply (quiet_rise (root ka 0 0 0) (atDate ka Q) rs G a f t).
 - rewrite visible_row,P. exact N.
 - exact H.
 - exact (conj (B 0 0 0) F).
Qed.
Local Transparent atR.
Lemma after_move d q s : atR d q (moveR d s)=atR d (S q) s.
Proof. induction q as [|q IH];[reflexivity|exact (f_equal (moveR d) IH)]. Qed.
Lemma idle_path k Q q z :
 6<=k -> rootShape k Q z -> rootLimit k (Q+q) -> Q mod 4+q<=3 -> rootStock k z ->
 exists w, tl w=tl z /\ rootShape k (Q+q) w /\
   sight k (Q+q) w=atR (lowD k 3) q (sight k Q z) /\
   forall b e,wideActions (upperP k) (atDate k) Q q b e z b e w.
Proof.
 intros K. revert Q z. induction q as [|q IH];intros Q z A L M H.
 - exists z. rewrite Nat.add_0_r. split;[reflexivity|]. split;[exact A|].
   split;[reflexivity|]. intros. repeat split.
 - destruct (idle_head _ _ _ K A (prior_limit k Q (Q+S q) K ltac:(lia) L) ltac:(lia) H)
     as (v & R & F & E).
   assert (J:S Q mod 4=Q mod 4+1).
   { symmetry. apply (Nat.mod_unique _ _ (Q/4));pose proof (Nat.div_mod Q 4 ltac:(lia));lia. }
   replace (Q+S q) with (S Q+q) in * by lia.
   destruct (IH (S Q) v (root_rise _ _ _ _ _ K eq_refl R A) L ltac:(lia) F) as (w & Y & B & P & T).
   exists w. split;[now rewrite Y|]. split;[exact B|]. split.
   + rewrite P,(sight_step _ _ _ _ K (sent_rise _ _ _ _ _ K eq_refl R A)). apply after_move.
   + intros b e. exists b,e,v. exact (conj (or_introl (onward _ _ b e _ _ R)) (T b e)).
Qed.
End lin3e578_idle.

Module lin3e578_move.
Import List lin3r_rules lin3e223_place lin3e502_date lin3e227_relay lin3e369_depth lin3e369_relay lin3e223_cycle lin3e221_loop lin3e137_cnt
 lin3e510_open lin3e525_young lin3e525_bridge lin3e224_margin lin3e228_loop.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.c2K lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e38_k2.kap2K lin3e504_age.aged lin3h15_e504_hist.due
 lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD balanceAt.
Definition roomAt n Q :=
 2*(18+4*S Q)<=cntA (S n) false /\
 margin (level n) (20+8*Q+8*2) (3+2*Q+2*2).
Import lin3e525_relay lin3e577_tick.
Theorem early_up n Fb R Q z z' c :
 let ka:=level n in Q<first_date ka ->
 freeAt n Fb R Q z c -> goesUp (upperP ka) (balanceAt ka (20+8*Q) (3+2*Q)) z z' ->
 exists dst, c -[tm]->+ dst /\ freeAt n Fb R (S Q) z' dst.
Proof.
 intros ka D H T. unfold freeAt in *. fold ka in H |- *.
 rewrite (proj2 (Nat.ltb_lt _ _) D) in H.
 pose proof (Nat.Div0.mul_div_le (ka-12) 8) as V. change (8*first_date ka<=ka-12) in V.
 assert (K:20<=ka) by lia.
 assert (N:20+8*Q+8+16<=cntA (S n) false).
 { pose proof (kL_ge (S n)). unfold cntA. unfold ka,level in *. destruct (Nat.even (S n));lia. }
 destruct (young_move n Fb c (20+8*Q) (3+2*Q) z z' R ltac:(fold ka;lia) ltac:(lia)
    ltac:(fold ka;lia) N (all_lower ka K Q D) H
    (fun X=>ltac:(pose proof (T (Z.of_N X)) as W;rewrite N2Z.id in W;exact W)))
    as (dst & P & A & B).
 exists dst. split;[exact P|].
 replace (20+8*S Q) with (20+8*Q+8) by lia.
 replace (3+2*S Q) with (S (S (3+2*Q))) by lia.
 destruct (S Q <? first_date ka) eqn:J;[exact A|]. apply Nat.ltb_ge in J.
 apply mature_at;[exact K|exact J|fold ka;lia| |].
 all: replace (20+8*S Q) with (20+8*Q+8) by lia;
      replace (3+2*S Q) with (S (S (3+2*Q))) by lia;assumption.
Qed.
Theorem free_up n Fb R Q z z' c :
 let ka:=level n in roomAt n Q ->
 freeAt n Fb R Q z c ->
 goesUp (upperP ka) (balanceAt ka (20+8*Q) (3+2*Q)) z z' ->
 exists dst, c -[tm]->+ dst /\ freeAt n Fb R (S Q) z' dst.
Proof.
 intros ka [J M] H T.
 destruct (lt_dec Q (first_date ka)) as [D|D];[exact (early_up _ _ _ _ _ _ _ D H T)|].
 assert (D0:first_date ka<=Q) by lia.
 unfold freeAt in *. fold ka in H |- *.
 rewrite (proj2 (Nat.ltb_ge _ _) D0) in H.
 rewrite (proj2 (Nat.ltb_ge (S Q) (first_date ka)) ltac:(lia)).
 unfold mature in *.
 assert (W:window ka (20+8*Q) (3+2*Q) 2)
   by exact (conj (current_range ka Q D0) (conj (le_n _) M)).
 pose proof (window_checks ka _ _ _ ltac:(unfold ka,level;lia) W 2 (le_n _)) as [A _].
 pose proof (window_both _ _ _ _ _ _ (proj1 H) (proj1 (proj2 (proj2 H))) W) as F.
 assert (U:upperStep ka (20+8*Q) (3+2*Q) z z').
 { intros x y _. pose proof (T (Z.of_N (bigToken x y))) as L.
   rewrite N2Z.id in L. exact L. }
 replace (18+4*S Q) with (fourMore (18+4*Q)) in J |- * by (unfold fourMore;lia).
 replace (20+8*S Q) with (nextEight (20+8*Q)) by (unfold nextEight;lia).
 replace (3+2*S Q) with (twoExtra (3+2*Q)) by (unfold twoExtra;lia).
 replace (20+8*Q+8*2) with (nextEight (nextEight (20+8*Q))) in A by (unfold nextEight;lia).
 replace (3+2*Q+2*2) with (twoExtra (twoExtra (3+2*Q))) in A by (unfold twoExtra;lia).
 destruct (relay_both n false _ _ _ _ _ _ _ R c J F (le_n _) A U H)
     as (mid & dst & w & _ & B & C & X).
 exists dst. exact (conj (progress_trans _ _ _ _ B C) X).
Qed.
End lin3e578_move.

Module lin3e578_stage.
Import lin3e223_place lin3e540_touch lin3e540_visit lin3r_rules lin3e221_loop lin3e558_action lin3e561_visit lin3e577_action lin3e578_move.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem wide_visit n Fb i Q a p z b e w c :
 let k:=level n in
 roomAt n Q -> e+3<=i ->
 wideAt (upperP k) (atDate k Q) a p z b e w ->
 stage n Fb i Q a p z c ->
 exists dst,c -[tm]->+ dst /\ stage n Fb i (S Q) b e w dst.
Proof.
 intros k R H [T|(-> & -> & V)].
 - exact (visit_step _ _ _ _ _ _ _ _ _ _ _ R H (proj1 (act_visit _ _ _ _ _ _ _ _ ) T)).
 - intros (A & B & C).
   rewrite (same_request k Q) in V.
   destruct (free_up n Fb A Q z w c R C V) as (s & Y & X).
   exists s. split;[exact Y|]. exists A. exact (conj B X).
Qed.
End Far.
End lin3e578_stage.

Module lin3e578_start.
Import lin3e549_bounds lin3e540_touch lin3r_rules lin3e91_chain lin3e221_loop lin3e578_head.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e551_call.onCall lin3e39_inst.lam3
 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
Section Far. Context {ic:lin3e476_step.Far}.
Definition wideStage n i src h b e depth t :=
 exists z c,rootCall (level n) h z /\ skipn depth (List.tl z)=t /\
   src -[tm]->+ c /\ stage n (Fb1R (S n)) i (callDate h) b e z c.
End Far.
End lin3e578_start.

Module lin3e582_cap.
Import List lin3e20_zone lin3e213_train lin3e230_cost lin3e366_train lin3e41_tow lin3e42_fast lin3e34_tr lin3e288_class lin3e257_gate lin3e525_tick
 lin3e560_gap lin3e564_receipt lin3e571_last lin3e529_rows lin3e233_mark lin3e281_clear lin3e280_gap lin3e582_child lin3e582_path lin3e536_limit
 lin3e297_weight lin3e292_price lin3e529_amount lin3e203_ret lin3e38_lvl lin3e276_stop lin3e552_max lin3e529_join lin3e279_rows lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma path_weight d r rs G g gf :
 let P:=dP d in let x:=outR d r (length rs) in
 RegA P -> readyRow d r rs G g gf -> short_input P x g gf ->
 Z.of_nat (stopMass P x g gf)<=8*p4 (S (Pnx P)).
Proof.
 intros P x R ((B & _ & E) & _ & (A & _) & T) [_ H].
 pose proof (last_bounded _ _ _ B) as U. change (lastPaid (dP d) r rs<=dM d) in U. rewrite E in U.
 pose proof (max_width _ (proj1 B)) as D.
 assert (Y:4*x<=4^Z.of_nat P) by (unfold P,x;clear - U D;lia).
 set (L:=Z.to_N (thirdGap P gf)).
 assert (W:2*Z.of_N L<p4 (S (Pnx P))) by (unfold L,P;rewrite Z2N.id by exact T;exact H).
 pose proof (weight_limit P x g L R Y A W) as F.
 unfold lin3e292_price.weight in F. unfold stopMass,difference. fold L.
 rewrite Z.sub_sub_distr. exact F.
Qed.
Lemma path_ceiling d r row e :
 let P:=dP d in let q:=S (Pnx P) in let z:=sizeD q (e-2) in
 let pr:=quote [d] [row] r e in
 RegA P -> shortPath d [] row [] r -> scales3 q (e-2) -> snd pr<=power z ->
 fst pr<=80*p4 z.
Proof.
 destruct row as [[[rs G] [g|]] [gf|]];try contradiction.
 intros P q z pr R [C [_ H]] Scale Bill.
 exact (token_ceiling q (e-2) (stopValue P (outR d r (length rs)) g gf)
  _ Scale (path_weight _ _ _ _ _ _ R C H) Bill).
Qed.
Theorem path_cap k i d ds row ss r e :
 let z:=sizeD (lin3e279_rows.child_size (d::ds)) (e-2) in
 let pr:=quote (d::ds) (row::ss) r e in
 (3<=k)%nat -> dP d=PL k i -> shortPath d ds row ss r ->
 scales3 (lin3e279_rows.child_size (d::ds)) (e-2) ->
 snd pr<=power z -> fst pr<=80*p4 z.
Proof.
 revert i d row ss r. induction ds as [|f fs IH];intros i d row ss r z pr K E T L M.
 - destruct ss as [|t ts].
   + exact (path_ceiling d r row e (eq_ind_r RegA (regA_PL k i K) E) T L M).
   + destruct row as [[[rs G] [g|]] [gf|]];try contradiction. exact (False_rect _ (proj2 T)).
 - destruct row as [[[rs G] [g|]] [gf|]];try contradiction.
   destruct ss as [|t ts];[exact (False_rect _ (proj2 T))|].
   destruct T as (_ & D & A).
   assert (U:dP f=PL k (S i)) by (rewrite D,E;reflexivity).
   exact (IH (S i) f t ts _ K U A L M).
Qed.
Theorem path_price k i d ds row ss r e :
 let z:=sizeD (lin3e279_rows.child_size (d::ds)) (e-2) in
 let v:=Z.to_nat (fst (quote (d::ds) (row::ss) r e)) in
 (3<=k)%nat -> dP d=PL k i -> shortPath d ds row ss r ->
 scales3 (lin3e279_rows.child_size (d::ds)) (e-2) ->
 fundedResult (d::ds) (row::ss) r e ->
 p4 (S z)<=Z.of_nat v<=80*p4 z.
Proof.
 intros z v K E T L [B [_ M]]. pose proof (path_cap _ _ _ _ _ _ _ _ K E T L M) as H.
 fold z in B,H. pose proof (four_pos (S z)). unfold v. rewrite Z2Nat.id by lia. auto.
Qed.
Local Open Scope nat_scope.
Lemma path_last p d ds row ss r v :
 shortPath d ds row ss r -> strongPrice p (Z.to_nat v) ->
 lastPrice p (zoneT (d::ds) (cleared (d::ds) (row::ss) r (Z.to_N v)) []).
Proof.
 revert d row ss r. induction ds as [|f ds IH];intros d row ss r T B;
 destruct row as [[[rs G] [g|]] [gf|]];try contradiction;
 destruct ss as [|s ss];try solve [exact (False_rect _ (proj2 T))].
 - exists (@nil lev),(lvOf (dP d) (empty_row d r (rs,G,Some g,Some gf) (Z.to_N v))).
   split;[reflexivity|apply read_cleared;exact B].
 - destruct (IH f s ss _ (proj2 (proj2 T)) B) as (t & w & E & Y).
   cbn [zoneT cleared]. exists (lvOf (dP d)
     (empty_row d r (rs,G,Some g,Some gf) (coin d r (rs,G,Some g,Some gf)))::t),w.
   split;[cbn [app];f_equal;exact E|exact Y].
Qed.
End lin3e582_cap.

Module lin3e582_step.
Import List lin3e9_inv lin3e20_zone lin3e41_tow lin3e223_place lin3e227_relay lin3e277_rows lin3e203_ret lin3e359_return lin3e371_row lin3e216_room
 lin3e221_loop lin3e525_bridge lin3e525_relay lin3e526_path lin3r_rules lin3r_round lin3b2_rle lin3c3_marker lin3e526_join lin3e476_step
 lin3e491_instances lin3e371_end lin3e532_budget lin3e306_descend lin3e306_contact lin3e299_loose lin3e539_limit lin3e539_unwind lin3e521_scale
 lin3e306_gap lin3e529_room lin3e540_touch lin3e537_drive lin3e582_path lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque balanceAt btoks lin3e237_value.price3 lin3r13_psi.psi p4 lin3e190_merge.mass lin3e529_amount.stopMass lin3e529_amount.stopValue
 lin3e366_drop.nextD lin3e366_drop.billD lin3e529_send.pricePair bigToken lin3e257_exit.exitR lin3h15_e504_hist.due lin3e257_div.token
 lin3e257_div.bill lin3h16_e507_seq.fee lin3e230_cost.thirdGap lin3h17_e512_turn.refund lin3h16_e512_range.payout lin3e280_gap.coin
 lin3e529_rows.quote lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue lin3e258_forecast.forecast lin3e252_amount.budget4.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem path_stop n Fb R Q d ds row t c :
 let ka:=level n in
 dP d=upperP ka ->
 shortPath d ds row t (balanceAt ka (20+8*Q) (3+2*Q)) ->
 freeAt n Fb R Q (zoneT (d::ds) (row::t) []) c ->
 exists dst, c -[tm]->+ dst /\ atShort n Fb R Q (d::ds) (row::t) dst.
Proof.
 intros ka E H F.
 destruct (free_up _ _ _ _ _ _ F) as (u & x & Y & A & B & C & ->).
 pose proof (shortPath_sound _ _ _ _ _ H) as Run. unfold run_rows in Run.
 rewrite E in Run.
 destruct (Run u x Y B C (freeLeft n Fb Q) R) as (dst & P & D).
 exists dst. split;[exact P|exists u,x;auto].
Qed.
Theorem driven_step n Fb Q ds ss C x v c p i :
 let ka:=level n in let r:=atDate ka Q in let e:=dbHeight C p in
 roomAt n Q -> spacing C p -> e+3<=i ->
 drives (upperP ka) ds ss r C x v ->
 stage n Fb i Q false p (zoneT ds ss [loose C v]) c ->
 exists dst, c -[tm]->+ dst /\
 stage n Fb i (S Q) true e (refill ds ss r (Z.to_nat (reward C p x v))) dst.
Proof.
 intros ka r e Reset Space Budget D0 (R & (f & bare & j & Idx & Money & Eq) & F).
 change (mk6 *> end_train p f (right_at bare j)=den R 0inf) in Eq.
 destruct (free_up _ _ _ _ _ _ F) as (s & m & Y0 & Data & A & B & ->).
 destruct (D0 s m Y0 A B (freeLeft n Fb Q) R)
   as (mid & Move & H).
 destruct (unwind_contact _ _ _ _ _ _ _ _ _ _ _ H) as ((Band & Ready) & Bs & Ge & E & Gap).
 pose proof (db_scale _ _ Space) as Size.
 destruct Space as (L & U).
 assert (D:p<e) by (unfold e;unfold PEof in *;clear - Size U;lia).
 destruct (spend i p e f D Budget Money) as (Room & Pay).
 set (h:=lin3e306_descend.left_gap C v).
 destruct (train_stop (PEof C) p (lin3e306_gap.deficit C x h) (contact_mass C x h)
   (ls (freeLeft n Fb Q) (btoks Bs)) f (right_at bare j) L ltac:(clear - U;lia)
   Band Ready ltac:(change (power e<=Z.of_nat f)%Z;clear - Room;lia))
   as (y & b & (Big & Token & Balance & Cost) & Run).
 rewrite Eq in Run. unfold contact_at in E. unfold h in Run. rewrite <-E in Run.
 destruct (store_train e b (right_at bare j) y (right_finite bare j)) as (T & Store & _).
 specialize (Gap y T (upperP ka)). unfold stored in Store. rewrite <-Store in Gap.
 change (p4 (S e)<=Z.of_nat y)%Z in Big.
 assert (Y:3<=y).
 { pose proof (compare_p4 1 (S e) ltac:(lia)) as U1.
   change (4<=p4 (S e))%Z in U1. clear - U1 Big. lia. }
 destruct (shift_room n Fb Q s m Bs y (trainE e b (right_at bare j)) T _ Reset Data Ge Y Gap)
   as (dst & Path & Out).
 exists dst. split.
 - exact (progress_trans _ _ _ _ Move (evstep_progress_trans _ _ _ _ Run Path)).
 - exists T. split.
   + exists b,bare,j. exact (conj Idx (conj (Pay b Balance) Store)).
   + change (Z.of_nat y=reward C p x v) in Token. rewrite <-Token,Nat2Z.id. exact Out.
Qed.
End Far.
End lin3e582_step.

Module lin3e582_visit.
Import lin3e227_relay lin3e223_place lin3e540_touch lin3e540_visit lin3e476_step lin3r_rules lin3e221_loop lin3e532_budget lin3e529_join lin3e529_rows
 lin3e491_instances lin3e561_visit lin3e571_last lin3e578_move lin3e578_stage lin3e582_flow lin3e582_step lin3e582_cap.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e554_guard.upperValue lin3e555_age.ageValue.
Local Transparent lin3e257_exit.exitR.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem route_visit n Fb i Q a p z b e w c :
 let k:=level n in 6<=k -> roomAt n Q -> e+3<=i ->
 routeAt (upperP k) (atDate k Q) a p z b e w ->
 stage n Fb i Q a p z c ->
 (a=true -> b=false -> lastPrice e w) /\
 exists dst,c -[tm]->+ dst /\ stage n Fb i (S Q) b e w dst.
Proof.
 intros k K Room Credit V. destruct V as [db p z w A|d ds row ss p a b j e D Stop Scale|
    ds ss C x v p Scan Space].
 - intro F. split;[congruence|].
   exact (wide_visit _ _ _ _ _ _ _ _ _ _ _ Room Credit
     (or_intror (conj eq_refl (conj eq_refl A))) F).
 - intros (R & (f & bare & u & Idx & Money & Store) & F).
   pose proof (short_grows j p) as G.
   destruct (spend _ _ _ _ G Credit Money) as [Funds Next].
   rewrite (same_request k Q) in Stop |- *.
   destruct (path_stop _ _ _ _ _ _ _ _ _ D Stop F) as (mid & A & H).
   destruct (restore_all n Fb R Q a b p f (right_at bare u) mid Room Scale Store
     (right_finite bare u) Funds H) as (Paid & dst & T & B & Eq & Out).
   split.
   + intros _ _. exact (path_last _ _ _ _ _ _ _ Stop
       (path_price k 1 d ds row ss _ p ltac:(lia) D Stop Scale Paid)).
   + exists dst. split;[exact (progress_trans _ _ _ _ A B)|].
     exists T. split;[|exact Out].
     exists (Z.to_nat (Z.of_nat f-snd (quote a b (lin3e227_relay.balanceAt k (20+8*Q) (3+2*Q)) p))),bare,u.
     exact (conj Idx (conj (credit_back _ _ _ _ _ _ _ G Money Paid) Eq)).
 - intro F. split;[congruence|]. exact (driven_step n Fb Q ds ss C x v c p i Room Space Credit Scan F).
Qed.
End Far.
End lin3e582_visit.

Module lin3e583_call.
Import List lin3e257_gate lin3e577_action lin3e577_path lin3e582_route lin3e582_flow lin3e582_tick lin3e583_pass.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad outR lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e39_inst.lam3
 lin3e39_inst.kap3K lin3e554_guard.upperValue lin3e555_age.ageValue lin3e257_forget.atR lin3e257_forget.moveR lin3h15_e504_hist.due
 lin3h15_e505_pay.exitPay lin3e257_div.token lin3e525_tick.lastPaid.
Local Transparent lin3e257_exit.exitR.
Lemma route_prior P f u q a p z b e w :
 wideActions P f u q a p z b e w -> routeActions P f u q a p z b e w.
Proof.
 revert u a p z. induction q as [|q IH];intros u a p z A;[exact A|].
 destruct A as (c & i & t & V & R).
 exists c,i,t. exact (conj (include_wide _ _ _ _ _ _ _ _ V) (IH _ _ _ _ R)).
Qed.
Lemma prior_pay d x g gf : enough d x g gf -> reserved d x g gf.
Proof.
 intro H. destruct (widen d x g gf H) as [B U]. exact (conj (old_route _ _ _ B) U).
Qed.
End lin3e583_call.

Module lin3e583_start.
Import lin3e582_flow lin3e583_pass.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e554_guard.upperValue lin3e555_age.ageValue.
Local Transparent lin3e257_exit.exitR.
Lemma route_steps P f Q q a p z b e w :
 routeActions P f Q q a p z b e w -> p<=e.
Proof.
 revert Q a p z. induction q as [|q IH];intros Q a p z A.
 - destruct A as (_ & -> & _). lia.
 - destruct A as (g & h & t & V & T). exact (Nat.le_trans _ _ _
     (route_order _ _ _ _ _ _ _ _ V) (IH _ _ _ _ T)).
Qed.
End lin3e583_start.

Module lin3e595_calls.
Import List lin3e525_tick lin3e255_tick lin3e546_gate lin3e546_cut lin3e223_place lin3e549_bounds lin3e540_touch lin3e551_read lin3e551_path
 lin3e551_gap lin3e551_call lin3e550_first lin3e544_head lin3e514_deficit lin3e555_age lin3e34_tr lin3e556_head lin3e558_idle lin3e558_pass
 lin3e558_root lin3e544_write lin3e551_stamp lin3e578_head lin3e578_idle lin3e578_gap lin3e582_flow lin3e583_pass lin3e583_call lin3e595_mass.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lin3e553_scan.upperAmount lin3e39_inst.lam3 lin3e39_inst.kap3K
 lin3e554_guard.upperValue ageValue lin3e257_forget.atR lin3e257_forget.moveR lin3h15_e504_hist.due lin3h15_e505_pay.exitPay lin3e257_div.token
 lastPaid.
Local Transparent lin3e257_exit.exitR.
Lemma regular_limit k x q :
 6<=k -> firstPrice k x -> q<=callDate x -> rootLimit k q.
Proof.
 intros K X H. exact (prior_limit k q (callDate (beyond x)) ltac:(lia)
   ltac:(unfold callDate,beyond in *;lia) (proj2 (proj2 (second_before_root k x ltac:(lia) X)))).
Qed.
Theorem regular_accept ka u a p z b e w :
 6<=ka -> rootCall ka u z -> rootLimit ka (callDate u) ->
 routeAt (upstairs ka) (ageBase ka u) a p (tl z) b e w ->
 exists v, routeAt (upperP ka) (atDate ka (callDate u)) a p z b e v /\ rootStock ka v /\ tl v=w /\
    rootShape ka (S (callDate u)) v /\ sent ka (callDate u) z v.
Proof.
 intros K0 T L V. assert (K:6<=ka) by lia.
 pose proof (regular_call_gate _ _ _ K0 T L) as A.
 unfold rootGate in A. rewrite <-(proj1 (call_fields _ _ _ T)) in A.
 rewrite <-(regular_amount _ _ _ K T L) in V.
 pose proof (proj1 T) as R.
 pose proof R as (rs & G & a0 & f & t & Y & _). subst z.
 rewrite visible_row in A. destruct a0 as [g|],f as [gf|];try contradiction.
 destruct A as (E & B & i & h & k & Pay). subst G.
 pose proof (proj1 (root_exit _ _ _ _ _ _ _ K R)) as H.
 destruct (proj2 (exact_payments _ _ _ _ _ _ _ K R) L) as (M & F).
 rewrite <-H in Pay.
 unfold onCall,sight in V. rewrite visible_row in V.
 exists (lvOf (upperP ka) (afterCarry (upperP ka) (atDate ka (callDate u)) rs g)::w).
 split.
 - refine (transfer_route (root ka i h k) (atDate ka (callDate u)) rs g gf a p t b e w
     (conj (M i h k) (conj F (eq_trans H (root_out ka (callDate u) i h k (length rs))))) B (prior_pay _ _ _ _ Pay) _).
   change (routeAt (upstairs ka)
    (further (upperP ka) (lastPaid (upperP ka) (atDate ka (callDate u)) rs) g gf) a p t b e w).
   rewrite H. exact V.
 - split;[exact (carry_stock _ _ _ _ _ w Pay)|]. split;[reflexivity|]. split.
   + exact (write_drop ka (callDate u) rs _ g (Some gf) t _ 0%N w K R (proj2 (budget_solid _ _ _ (M i h k)))).
   + exact (sent_full _ _ _ _ _ _ _ _ K R (proj1 (proj2 (proj1 Pay)))).
Qed.
Theorem regular_call k u x a p z b e w :
 6<=k -> firstPrice k x -> u<x -> rootCall k u z ->
 routeAt (upstairs k) (ageBase k u) a p (tl z) b e w ->
 exists y,routeActions (upperP k) (atDate k) (callDate u) 4 a p z b e y /\
   rootCall k (S u) y /\ tl y=w.
Proof.
 intros K X U T V. assert (K0:6<=k) by lia.
 destruct (regular_accept _ _ _ _ _ _ _ _ K T
    (regular_limit k x (callDate u) K X ltac:(unfold callDate;lia)) V) as (v & A & B & E & R & D).
 pose proof (gap_call _ _ _ _ K0 T D) as G.
 assert (J:S (callDate u) mod 4=0).
 { symmetry. apply (Nat.mod_unique _ _ (3+u));unfold callDate;lia. }
 destruct (idle_path k (S (callDate u)) 3 v K0 R
    (regular_limit k x (S (callDate u)+3) K X ltac:(unfold callDate;lia)) ltac:(lia) B) as (y & H & C & Y & L).
 exists y. split;[exists b,e,v;exact (conj A (route_prior _ _ _ _ _ _ _ _ _ _ (L b e)))|].
 split;[|exact (eq_trans H E)].
 replace (S (callDate u)+3) with (callDate (S u)) in C,Y by (unfold callDate;lia).
 replace (S (callDate u)) with (launch (S u)) in Y by (unfold callDate,launch;lia).
 split;[exact C|]. exists v. exact (conj G Y).
Qed.
Theorem regular_calls k u q x a p z b e w :
 6<=k -> firstPrice k x -> u+q<=x -> rootCall k u z ->
 routeActions (upstairs k) (ageBase k) u q a p (tl z) b e w ->
 exists y,routeActions (upperP k) (atDate k) (callDate u) (4*q) a p z b e y /\
   rootCall k (u+q) y /\ tl y=w.
Proof.
 intros K X. revert u a p z. induction q as [|q IH];intros u a p z U T V.
 - destruct V as (-> & -> & <-). rewrite Nat.add_0_r. exists z.
   split;[repeat split|exact (conj T eq_refl)].
 - destruct V as (g & h & v & A & F).
   destruct (regular_call k u x _ _ _ _ _ _ K X ltac:(lia) T A) as (s & W & D & E).
   rewrite <-E in F.
   destruct (IH (S u) g h s ltac:(lia) D F) as (y & B & C & J).
   exists y. replace (u+S q) with (S u+q) by lia. split;[|exact (conj C J)].
   replace (4*S q) with (4+4*q) by lia.
   apply (route_join _ _ _ 4 (4*q) _ _ _ g h s _ _ _ W).
   replace (callDate u+4) with (callDate (S u)) by (unfold callDate;lia). exact B.
Qed.
End lin3e595_calls.

Module lin3e595_route.
Import lin3e546_gate lin3e546_cut lin3e223_place lin3e549_bounds lin3e548_count lin3e540_touch lin3e550_first lin3e514_deficit lin3e555_age
 lin3e476_step lin3r_rules lin3e91_chain lin3e221_loop lin3e559_prefix lin3e559_entry lin3e571_last lin3e578_move lin3e578_head lin3e578_start
 lin3e582_flow lin3e582_visit lin3e583_pass lin3e583_chain lin3e583_start lin3e595_calls.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e551_call.onCall lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e554_guard.upperValue ageValue.
Local Transparent lin3e257_exit.exitR.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem regular_run n Fb i Q q a p z b e w c src :
 let k:=level n in 6<=k -> 0<Q -> rootLimit k (Q+q) -> e+3<=i ->
 routeActions (upperP k) (atDate k) Q q a p z b e w ->
 src -[tm]->+ c -> stage n Fb i Q a p z c ->
 exists dst,src -[tm]->+ dst /\ stage n Fb i (Q+q) b e w dst.
Proof.
 revert Q a p z c. induction q as [|q IH];intros Q a p z c k K H L Cap A J Y.
 - destruct A as (-> & -> & ->). rewrite Nat.add_0_r. exists c. auto.
 - destruct A as (g & h & t & V & F).
   assert (M:h<=e) by exact (route_steps _ _ _ _ _ _ _ _ _ _ F).
   assert (R:roomAt n Q).
   { destruct Q as [|u];[lia|].
     exact (proj2 (ceiling_count n u ltac:(fold k;lia)
        (prior_limit k u (S u+S q) ltac:(lia) ltac:(lia) L))). }
   destruct (proj2 (route_visit n Fb i Q a p z g h t c ltac:(lia) R ltac:(lia) V Y)) as (s & D & E).
   replace (Q+S q) with (S Q+q) in L |- * by lia.
   exact (IH (S Q) g h t s K ltac:(lia) L Cap F (progress_trans _ _ _ _ J D) E).
Qed.
Lemma regular_route n i src j x h b e w :
 let k:=level n in 6<=k -> firstPrice k x -> atHandoff n i src j ->
 h<=x -> e+3<=i ->
 routeActions (upstairs k) (ageBase k) 0 h false (jump_at k) (firstAbove k j) b e w ->
 wideStage n i src h b e 0 w.
Proof.
 intros k K X (_ & _ & O & z & T & E & c & P & S0) H Cap V.
 fold k in E,O,T,S0. rewrite <-E in V.
 pose proof (from_schedule k 0 j _ _ _ ltac:(lia) (proj2 (call_span _ _ _ _ _ _ O T))) as U.
 destruct (regular_calls k 0 h x _ _ _ _ _ _ K X H U V) as (s & B & F & D).
 replace (0+h) with h in F by lia.
 assert (A:callDate 0+4*h=callDate h) by (unfold callDate;lia).
 destruct (regular_run n (Fb1R (S n)) i (callDate 0) (4*h) _ _ _ _ _ _ c src K
    ltac:(unfold callDate;lia)
    (regular_limit k x (callDate 0+4*h) K X ltac:(unfold callDate;lia)) Cap B P S0) as (dst & L & Z0).
 rewrite A in Z0. exists s,dst. exact (conj F (conj D (conj L Z0))).
Qed.
Theorem regular_cover n i src j x :
 let k:=level n in 6<=k -> firstPrice k x -> atHandoff n i src j ->
 routeCovered (upstairs k) (ageBase k) i x 0 false (jump_at k) (firstAbove k j).
Proof.
 intros k K X T q p z e w H Cap A V N.
 pose proof (route_order _ _ _ _ _ _ _ _ V).
 destruct (regular_route n i src j x q true p z K X T ltac:(lia) ltac:(lia) A)
   as (y & c & B & E & D & R).
 change (List.tl y=z) in E. rewrite <-E in V.
 rewrite Nat.add_0_l in V,H.
 pose proof (regular_limit k x (callDate q) K X ltac:(unfold callDate;lia)) as L.
 destruct (regular_accept k q true p y false e w K B L V) as (v & Step & _ & J & _).
 assert (Room:roomAt n (callDate q)).
 { destruct (callDate q) as [|l] eqn:Q.
   - unfold callDate in Q. lia.
   - exact (proj2 (ceiling_count n l ltac:(fold k;lia) (prior_limit k l (S l) ltac:(lia) ltac:(lia) L))). }
 rewrite <-J in N |- *. apply price_tail;[|exact N].
 exact (proj1 (route_visit n _ i (callDate q) true p y false e v c ltac:(fold k;lia)
    Room Cap Step R) eq_refl eq_refl).
Qed.
End Far.
End lin3e595_route.

Module lin3e626_clock.
Import lin3e617_path lin3e551_gap lin3e549_bounds lin3e565_seed.
Lemma caller_clock ds j :
 clockAt ds j+3=4^length ds*(j+3).
Proof.
 induction ds as [|d ds IH];[cbn;lia|].
 cbn [clockAt length]. rewrite Nat.pow_succ_r',<-Nat.mul_assoc,<-IH. unfold thirdDate. lia.
Qed.
Definition afterDate ds j := S (callDate (clockAt ds (S j)-1)).
Theorem family_clock ds j :
 afterDate ds j=launch (clockAt ds (S j)) /\
 afterDate ds j+4=4^(S (length ds))*(j+4).
Proof.
 pose proof (caller_clock ds (S j)) as H. pose proof (Nat.pow_nonzero 4 (length ds) ltac:(lia)).
 unfold afterDate,launch,callDate. rewrite Nat.pow_succ_r'. replace (j+4) with (S j+3) by lia.
 rewrite <-Nat.mul_assoc,<-H. nia.
Qed.
End lin3e626_clock.

Module lin3e630_odd.
Import lin3e570_slots lin3e41_tow lin3e525_tick lin3e557_fields lin3e570_quiet lin3e570_row lin3e583_lift lin3e20_zone lin3e42_fast lin3e558_quiet
 lin3e570_lift lin3e582_flow lin3e583_pass.
Lemma odd_offsets u :
 u mod 2=1 ->
 S (u/2)=S u/2 /\ S (u/2)=S (S u)/2 /\ S (S (u/2))=S (S (S u))/2.
Proof.
 intro E.
 pose proof (Nat.div_mod u 2 ltac:(lia)). pose proof (Nat.mod_upper_bound u 2 ltac:(lia)).
 pose proof (Nat.div_mod (S u) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S u) 2 ltac:(lia)).
 pose proof (Nat.div_mod (S (S u)) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S (S u)) 2 ltac:(lia)).
 pose proof (Nat.div_mod (S (S (S u))) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (S (S (S u))) 2 ltac:(lia)). lia.
Qed.
Lemma odd_slots d r h G :
 h mod 2=1 ->
 slot3 d r h G=((h+3)/2,sixGap (dP d),Some (feeAt d r h),Some (savedAt d r h G)).
Proof.
 intro H. destruct (odd_offsets h H) as (A & B & C).
 unfold slot3. rewrite three_slots. replace (h+3) with (S (S (S h))) by lia.
 unfold feeAt,savedAt,rowPrice. rewrite <-A,<-B,<-C. reflexivity.
Qed.
Theorem odd_four_detail d r h G z a p t b e v :
 RegA (dP d) -> h mod 2=1 -> routeGate d r h G -> emptySlots d r h G z t ->
 routeAt (Pnx (dP d)) (sentAt d r h G) a p t b e v ->
 exists w s,routeActions (dP d) (rowIn d r) h 3 a p z a p s /\
   routeAt (dP d) (rowIn d r (h+3)) a p s b e w /\ List.tl w=v /\
   emptySlots d r (h+4) (keptAt d r h) w v.
Proof.
 intros R H (F & L & B) (A & E & T) V.
 destruct (row_three d r h G z a p (fun u U=>F u ltac:(lia)) A E) as (s & W & J & Y & D).
 rewrite (odd_slots d r h G H) in D.
 pose proof (row_view _ _ _ _ _ _ _ J D) as Z0. rewrite Y,T in Z0.
 assert (C:(4100<=feeAt d r h)%N).
 { pose proof (proj2 J) as O. rewrite Z0 in O. apply read_stock in O. exact (proj2 O). }
 pose proof (row_slots_paid d r (h+3) (F (h+3) ltac:(lia))) as Q.
 pose proof (proj1 (proj2 (proj1 (proj1 Q)))) as M.
 destruct (row_transfer d _ _ _ _ _ a p t b e v R Q (proj1 (price_position d r (h+3) M))
    C L B V) as (w & m & U & K & P & X & O1).
 rewrite <-Z0 in U,O1. exists w,s.
 split;[exact (route_include _ _ _ _ _ _ _ _ _ _ W)|]. split;[exact U|]. split;[exact X|].
 replace (h+4) with (S (h+3)) by lia.
 pose proof (hold_row _ _ _ _ _ M J O1 K) as I0.
 exact (conj I0 (conj (row_clock _ _ _ _ _ I0 (ex_intro _ m P)) X)).
Qed.
Theorem odd_four d r h G z a p t b e v :
 RegA (dP d) -> h mod 2=1 -> routeGate d r h G -> emptySlots d r h G z t ->
 routeAt (Pnx (dP d)) (sentAt d r h G) a p t b e v ->
 exists w,routeActions (dP d) (rowIn d r) h 4 a p z b e w /\
   emptySlots d r (h+4) (keptAt d r h) w v.
Proof.
 intros R H F E V. destruct (odd_four_detail _ _ _ _ _ _ _ _ _ _ _ R H F E V) as (w & s & A & B & T & L).
 exists w. split;[|exact L].
 apply (route_join _ _ h 3 1 _ _ _ a p s _ _ _ A).
 exists b,e,w. split;[exact B|]. repeat split;reflexivity.
Qed.
End lin3e630_odd.

Module lin3e627_arrive.
Import lin3r_rules lin3r_round lin3b1_jump lin3e9_inv lin3e582_child lin3e277_balance lin3e276_trail lin3e230_enter lin3e20_zone lin3e20_asc
 lin3e34_tr lin3e41_tow lin3e258_forecast lin3e9_unit lin3e230_cost.
Inductive transfers : nat -> nat -> Z -> list lev -> nat -> Z -> list lev -> Prop :=
| here P r z : transfers 0 P r z P r z
| deeper depth d r rs G g gf z C a w :
 readyRow d r rs G g gf ->
 transfers depth (Pnx (dP d)) (forecast d r (length rs,G,Some g,Some gf)) z C a w ->
 transfers (S depth) (dP d) r (lvOf (dP d) (rs,G,Some g,Some gf)::z) C a w.
Inductive savedLeft : nat -> side -> side -> Prop :=
| beforeRows l : savedLeft 0 l l
| afterRow depth P rs r s n Bs l last :
 left_labels P rs r s n Bs -> ge2 Bs ->
 savedLeft depth (ls l (btoks Bs)) last ->
 savedLeft (S depth) l last.
Definition entering P r z R l c :=
 exists s n G, (s<=2*LpN (S P))%N /\ (Z.of_N G-Z.of_N (bOf (S P) s)=r)%Z /\
 c=upAt P l s n G (denZ P z R).
Theorem descend depth P r z C a w R l c :
 transfers depth P r z C a w -> entering P r z R l c ->
 exists y dst,savedLeft depth l y /\ c -[tm]->* dst /\ (0<depth -> c -[tm]->+ dst) /\ entering C a w R y dst.
Proof.
 intro A. revert l c. induction A as [P r z|depth d r rs G g gf z C a w H A IH];intros l c T.
 - exists l,c. split;[constructor|]. split;[apply evstep_refl|]. split;[lia|exact T].
 - destruct T as (s & n & Y & S0 & E & ->).
   destruct (route_child d r rs G g gf s n Y H S0 E) as (Bs & u & m & Labels & Ge & M & Path).
   destruct (child_arrival d r (length rs) G g gf u m (proj2 (proj2 (proj2 H))) M) as [B D].
   specialize (Path l (runsZ (Pnx (dP d)) z R)).
   destruct (IH (ls l (btoks Bs)) (upAt (Pnx (dP d)) (ls l (btoks Bs)) u m
     (Z.to_N (thirdGap (dP d) gf)) (denZ (Pnx (dP d)) z R))
     (ex_intro _ u (ex_intro _ m (ex_intro _ _ (conj B (conj D eq_refl))))))
      as (y & dst & L & V & _ & F).
   exists y,dst. split;[exact (afterRow _ _ _ _ _ _ _ _ _ Labels Ge L)|].
   exact (conj (evstep_trans _ _ _ _ (progress_evstep _ _ _ Path) V) (conj (fun _=>progress_evstep_trans _ _ _ _ Path V) F)).
Qed.
End lin3e627_arrive.

Module lin3e614_lift.
Import lin3e595_calls lin3e223_place lin3e514_deficit lin3e540_touch lin3e549_bounds lin3e550_first lin3e551_gap lin3e555_age lin3e578_head
 lin3e578_idle lin3e583_call lin3e583_pass lin3e544_head lin3e558_idle.
Local Opaque firstPrice rootShape rootStock restoredHead ageBase upperP atDate.
Definition resumeAt k u z :=
 rootShape k (launch u) z /\ rootStock k z /\ restoredHead k u z.
Theorem resume_calls k u x q z w :
 6<=k -> firstPrice k x -> u+q<=x -> resumeAt k u z ->
 routeActions (upstairs k) (ageBase k) u q false 0 (List.tl z) false 0 w ->
 exists s,routeActions (upperP k) (atDate k) (launch u) (3+4*q) false 0 z false 0 s /\
   rootCall k (u+q) s /\ List.tl s=w.
Proof.
 intros K X L (R & B & G) T.
 assert (J:launch u mod 4=0) by (unfold launch;rewrite Nat.mul_comm;apply Nat.mod_mul;lia).
 destruct (idle_path k (launch u) 3 z ltac:(lia) R
    (regular_limit k x (launch u+3) K X ltac:(unfold launch,callDate;lia)) ltac:(lia) B)
    as (y & H & C & Y & A).
 assert (Call:rootCall k u y) by (split;[exact C|exists z;exact (conj G Y)]).
 rewrite <-H in T.
 destruct (regular_calls k u q x false 0 y false 0 w K X L Call T) as (s & V & N).
 exists s. split;[|exact N].
 exact (route_join _ _ (launch u) 3 (4*q) _ _ _ _ _ _ _ _ _
   (route_prior _ _ _ _ _ _ _ _ _ _ (A false 0)) V).
Qed.
End lin3e614_lift.

Module lin3e615_parent.
Import List lin3e20_zone lin3e41_tow lin3e42_fast lin3e565_seed lin3e566_stream lin3e570_row lin3e570_ready lin3e570_block lin3e570_chain
 lin3e566_core lin3e582_flow lin3e583_pass lin3e583_lift lin3e583_block lin3e615_edit.
Local Opaque lin3e93_sweep.p4.
Lemma paid_parent d r h z t v :
 overRow d r h z t -> t<>[] -> overRow d r h (paidRows v z) (paidRows v t).
Proof.
 intros (((A & E) & B) & V & T) L.
 destruct A as (rs & G & a & b & s & -> & M).
 change (s=t) in T. subst s. rewrite paid_cons by exact L.
 split;[|exact (conj V eq_refl)].
 split;[|exact B]. split;[|exact E].
 exists rs,G,a,b,(paidRows v t). exact (conj eq_refl M).
Qed.
Lemma parent_receipt d r h z p t e v :
 RegA (dP d) -> (forall l,l<=S h -> routePaid d r l) -> overRow d r h z t ->
 routeAt (Pnx (dP d)) (childClock d r h) true p t false e v ->
 exists s w,routeActions (dP d) (rowIn d r) (thirdDate h) 3 true p z true p s /\
   routeAt (dP d) (rowIn d r (thirdDate h+3)) true p s false e w /\
   overRow d r (S h) w v.
Proof.
 intros R F T V. unfold overRow in T |- *.
 replace (thirdDate (S h)) with (thirdDate h+4) by (unfold thirdDate;lia).
 replace (thirdDate h) with (localDate (S h)) in * by (unfold thirdDate,localDate;lia).
 rewrite <-(route_sent d r h R F) in V.
 destruct (route_four_detail d r (localDate (S h)) (rowGap d r h) z true p t false e v R
   ltac:(unfold localDate;symmetry;apply (Nat.mod_unique _ _ (2+h));lia)
   (route_gate d r h R (F h ltac:(lia)) (F (S h) ltac:(lia))) T V) as (w & s & A & B & E & O).
 rewrite <-kept_gap by exact (proj1 (proj2 (route_lv _ _ _ (F h ltac:(lia))))).
 exists s,w. auto.
Qed.
End lin3e615_parent.

Module lin3e614_free.
Import lin3r_rules lin3e221_loop lin3e223_place lin3e371_end lin3e521_scale lin3e525_depth lin3e525_bridge lin3e525_relay lin3e540_touch
 lin3e540_visit lin3e577_tick lin3e578_move lin3e582_flow lin3e583_pass.
Lemma actions_order P f q h a p z b e w :
 routeActions P f q h a p z b e w -> p<=e.
Proof.
 revert q a p z. induction h as [|h IH];intros q a p z T.
 - destruct T as (_ & -> & _). lia.
 - destruct T as (d & i & t & A & B).
   exact (Nat.le_trans _ _ _ (route_order _ _ _ _ _ _ _ _ A) (IH _ _ _ _ B)).
Qed.
Lemma flat_action P r a p z b i w :
 routeAt P r a p z b i w -> i=p -> goesUp P r z w.
Proof.
 intro V.
 destruct V as [db p z w A|d ds row ss p a b j e D Stop Scale|ds ss C x v p Scan Space].
 - intros _. exact A.
 - pose proof (short_grows j p). unfold e in *. lia.
 - unfold dbHeight,endHeight in *. lia.
Qed.
Local Opaque freeAt upperP.
Lemma free_single n Fb R Q z t c :
 lin3e525_relay.roomAt n Q -> freeAt n Fb R Q z c ->
 goesUp (upperP (level n)) (atDate (level n) Q) z t ->
 exists s,c -[tm]->+ s /\ freeAt n Fb R (S Q) t s.
Proof.
 unfold atDate. exact (lin3e578_move.free_up n Fb R Q z t c).
Qed.
Local Opaque atDate goesUp lin3e525_relay.roomAt.
Theorem free_actions n Fb R Q h a p z b w c :
 lin3e525_relay.roomAt n (Q+h-1) ->
 routeActions (upperP (level n)) (atDate (level n)) Q h a p z b p w ->
 freeAt n Fb R Q z c ->
 exists dst, c -[tm]->* dst /\ freeAt n Fb R (Q+h) w dst.
Proof.
 revert Q a z c. induction h as [|h IH];intros Q a z c L T H.
 - destruct T as (_ & _ & ->). exists c. rewrite Nat.add_0_r. split;[constructor|exact H].
 - destruct T as (d & i & t & V & B).
   assert (E:i=p) by (pose proof (actions_order _ _ _ _ _ _ _ _ _ _ B);
      pose proof (route_order _ _ _ _ _ _ _ _ V);lia). subst i.
   assert (Less:Q<=Q+S h-1) by (clear;lia).
   pose proof (earlier_room n Q _ Less L) as Room.
   pose proof (flat_action _ _ _ _ _ _ _ _ V eq_refl) as Step.
   destruct (free_single n Fb R Q z t c Room H Step) as (s & P & F).
   replace (Q+S h) with (S Q+h) in * by lia.
   destruct (IH _ _ _ _ L B F) as (dst & U & A).
   exists dst. exact (conj (progress_evstep _ _ _ (progress_evstep_trans _ _ _ _ P U)) A).
Qed.
End lin3e614_free.

Module lin3e614_save.
Import lin3e213_train lin3e214_end lin3e216_room lin3e20_zone lin3e42_fast lin3e229_hit lin3e230_cost lin3e274_return lin3e288_reserve lin3e297_saved
 lin3e297_interval lin3e525_tick lin3e536_flow lin3e613_wide lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque p4.
Definition wideCredit P v := p4 (4+PEof (Pnx P))<=Z.of_nat v.
Lemma save_room P v a b x g :
 let C:=Pnx P in let G:=save P (N.of_nat v) a b in let u:=further P x g G in
 RegA P -> wideCredit P v -> 0<=a -> 0<=b -> 4*b<=4^Z.of_nat P ->
 0<=hitValue P x (Z.of_N g) -> 2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2) ->
 0<=thirdGap P G /\ ~narrowSeed C u /\ 2048*p4 (C+C)<=u.
Proof.
 intros C G u R L A B U H V. unfold wideCredit in L.
 pose proof (wide_save P v R (Z.le_trans _ _ _ (compare_p4 (S (PEof (Pnx P))) (4+PEof (Pnx P)) ltac:(lia)) L)
   a b x g A B U H V) as [_ N].
 pose proof (saved_bounds P (N.of_nat v) a b R A B U) as M. rewrite p4plus in M. fold G in M.
 pose proof (lin3e274_return.next_scale P) as E.
 pose proof (bill_interval _ _ _ R H V) as F.
 assert (J:(S C<=C+C)%nat) by (unfold C,Pnx;lia).
 pose proof (compare_p4 _ _ J) as O.
 replace (4+PEof (Pnx P))%nat with (8+(C+C))%nat in L by (unfold C,PEof;lia).
 rewrite p4plus in L. change (p4 8) with 65536 in L.
 pose proof (four_pos (C+C)). fold C in E,F.
 split;[lia|]. split;[exact N|unfold u,further;lia].
Qed.
End lin3e614_save.

Module lin3e614_run.
Import lin3r_rules lin3e221_loop lin3e223_place lin3e525_depth lin3e525_bridge lin3e525_relay lin3e540_touch lin3e582_flow lin3e583_pass lin3e614_free.
Local Opaque atDate upperP freeAt lin3e525_relay.roomAt.
Theorem run_flat n Fb R Q h a p z b w c :
 lin3e525_relay.roomAt n (Q+S h) ->
 routeActions (upperP (level n)) (atDate (level n)) Q (S h) a p z b p w ->
 freeAt n Fb R Q z c ->
 exists dst, c -[tm]->+ dst /\ freeAt n Fb R (Q+S h) w dst.
Proof.
 intros L (d & i & t & V & B) H.
 assert (E:i=p) by (pose proof (actions_order _ _ _ _ _ _ _ _ _ _ B);
    pose proof (route_order _ _ _ _ _ _ _ _ V);lia). subst i.
 assert (Less:Q<=Q+S h) by (clear;lia).
 pose proof (earlier_room n Q _ Less L) as Room.
 pose proof (flat_action _ _ _ _ _ _ _ _ V eq_refl) as Step.
 destruct (free_single n Fb R Q z t c Room H Step) as (s & P & F).
 replace (Q+S h) with (S Q+h) in * by lia.
 destruct (free_actions n Fb R (S Q) h d p t b w s
    (earlier_room n _ (S Q+h) (Nat.le_sub_l _ _) L) B F) as (dst & U & A).
 exists dst. exact (conj (progress_evstep_trans _ _ _ _ P U) A).
Qed.
End lin3e614_run.

Module lin3e614_tower.
Import List lin3e20_zone lin3e41_tow lin3e42_fast lin3e537_cross lin3e565_seed lin3e570_row lin3e570_lift lin3e570_ready lin3e570_chain lin3e582_flow
 lin3e583_pass lin3e583_block lin3e614_save lin3e614_free.
Fixpoint duration (depth:nat) :=
 match depth with 0=>8 | S i=>4*duration i end.
Lemma relabel P f h q a p z b w c e :
 routeActions P f h q a p z b p w -> routeActions P f h q c e z c e w.
Proof.
 revert h a z. induction q as [|q IH];intros h a z T.
 - destruct T as (_ & _ & ->). repeat split.
 - destruct T as (y & i & t & A & B).
   assert (J:i=p) by (pose proof (actions_order _ _ _ _ _ _ _ _ _ _ B);
     pose proof (route_order _ _ _ _ _ _ _ _ A);lia). subst i.
   exists c,e,t. split;[exact (ascendAt _ _ _ _ _ _ (flat_action _ _ _ _ _ _ _ _ A eq_refl))|].
   exact (IH _ _ _ B).
Qed.
End lin3e614_tower.

Module lin3e617_lift.
Import lin3r_rules lin3e595_calls lin3e514_deficit lin3e549_bounds lin3e550_first lin3e555_age lin3e578_head lin3e583_pass lin3e221_loop
 lin3e525_bridge lin3e525_depth lin3e548_count lin3e614_run lin3e617_path.
Local Opaque firstPrice rootCall freeAt ageBase lin3e223_place.upperP lin3e540_touch.atDate.
Lemma tick_scale ds q : ticks ds q=4^length ds*q.
Proof.
 induction ds as [|a s IH];[cbn [ticks length Nat.pow];lia|].
 cbn [ticks length Nat.pow]. rewrite IH. lia.
Qed.
Definition pending n Fb R ds C g j t c :=
 let k:=level n in
 exists s,rootCall k (clockAt ds j) s /\
 callers ds (upstairs k) (ageBase k) (List.tl s) C g j t /\
 freeAt n Fb R (callDate (clockAt ds j)) s c.
Theorem advance_calls n Fb R ds C g j t c x q w :
 let k:=level n in
 6<=k -> firstPrice k x -> clockAt ds (j+q)<=x -> 0<q ->
 pending n Fb R ds C g j t c -> due ds (j+q) ->
 routeActions C g j q false 0 t false 0 w ->
 exists dst,c -[tm]->+ dst /\ pending n Fb R ds C g (j+q) w dst.
Proof.
 intros k K X L Q (s & B & T & H) D V.
 destruct (calls_continue _ _ _ _ _ _ _ _ T _ _ _ _ _ _ D V) as (a & Path & Y).
 rewrite clock_ticks in L.
 destruct (regular_calls k _ _ x _ _ _ _ _ _ K X L B Path) as (z & Run & Call & E).
 pose proof (proj2 (ceiling_count n (callDate (clockAt ds j+ticks ds q))
    K
    (regular_limit k x (callDate (clockAt ds j+ticks ds q)) K X ltac:(unfold callDate;lia)))) as Room.
 assert (Non:0<ticks ds q) by (rewrite tick_scale;apply Nat.mul_pos_pos;[pose proof (Nat.pow_nonzero 4 (length ds) ltac:(lia));lia|lia]).
 remember (4*ticks ds q) as steps eqn:Eq in Run. destruct steps;[lia|].
 assert (J:callDate (clockAt ds j)+S steps=callDate (clockAt ds j+ticks ds q))
    by (unfold callDate;lia).
 destruct (run_flat n Fb R (callDate (clockAt ds j)) steps false 0 s false z c
   (earlier_room n (callDate (clockAt ds j)+S steps) (S (callDate (clockAt ds j+ticks ds q))) ltac:(rewrite J;lia) Room) Run H) as (dst & P & F).
 exists dst. split;[exact P|]. exists z. rewrite clock_ticks,E. rewrite J in F.
 exact (conj Call (conj Y F)).
Qed.
End lin3e617_lift.

Module lin3e619_request.
Import List lin3e565_seed lin3e582_flow lin3e583_pass lin3e583_chain lin3e615_parent lin3e617_path.
Local Opaque lin3e93_sweep.p4 lin3e19_cert.debc lin3e27_law.U16' lin3e227_upper.tollL lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e230_cost.thirdGap.
Definition toRequest P f j h p z e w :=
 exists q s,j+q=h /\ routeActions P f j q true p z true p s /\
   routeAt P (f h) true p s false e w.
Theorem request_lift ds P f z C g j t :
 callers ds P f z C g j t -> forall p e v,
 due ds (S j) -> routeAt C (g j) true p t false e v ->
 exists h w,S h=clockAt ds (S j) /\
  toRequest P f (clockAt ds j) h p z e w /\
  callers ds P f w C g (S j) v.
Proof.
 intro A. induction A as [P f j t|d r xs z w C g j t R O X IH];intros p e v D U.
 - exists j,v. split;[reflexivity|]. split;[|constructor].
   exists 0,t. split;[apply Nat.add_0_r|]. split;[repeat split|exact U].
 - destruct D as [L B].
   destruct (IH p e v B U) as (h & y & E & (q & s & Eq & Run & Step) & Y).
   rewrite <-E in L. subst h.
   destruct (route_chain d r (clockAt xs j) q z w true p true p s R
     (fun i I=>L i (le_S _ _ I)) O Run) as (a & First & Slots).
   destruct (parent_receipt _ _ _ _ _ _ _ _ R L Slots Step) as (b & c & V & W & T).
   exists (thirdDate (clockAt xs j+q)+3),c.
   split;[cbn [clockAt];rewrite <-E;unfold thirdDate;lia|].
   split.
   + exists (4*q+3),b. split;[cbn [clockAt];unfold thirdDate;lia|]. split;[|exact W].
     refine (route_join _ _ _ (4*q) 3 _ _ _ _ _ _ _ _ _ First _).
     replace (thirdDate (clockAt xs j)+4*q) with (thirdDate (clockAt xs j+q)) by (unfold thirdDate;lia).
     exact V.
   + apply (oneCaller _ _ _ _ y _ _ _ _ R);[rewrite <-E;exact T|exact Y].
Qed.
End lin3e619_request.

Module lin3e627_transfer.
Import lin3e20_zone lin3e230_cost lin3e34_tr lin3e41_tow lin3e525_tick lin3e526_scan lin3e558_quiet lin3e570_lift lin3e570_quiet lin3e570_row
 lin3e570_slots lin3e582_route lin3e583_lift lin3e583_pass lin3e627_arrive.
Lemma full_transfer depth d r rs g gf x t C a w :
 let P:=dP d in
 scanned d r rs -> lastPaid P r rs=x ->
 (4100<=g)%N -> route P x g -> (0<=thirdGap P gf)%Z ->
 transfers depth (Pnx P) (further P x g gf) t C a w ->
 transfers (S depth) P r (lvOf P (rs,sixGap P,Some g,Some gf)::t) C a w.
Proof.
 intros P B <- F L A V. pose proof (proj2 (proj2 B)) as E.
 unfold P in *. rewrite E in L,V.
 exact (deeper _ d _ _ _ _ _ _ _ _ _ (conj B (conj (conj eq_refl F) (conj L A))) V).
Qed.
Lemma before_transfer depth d r h G z a p t C b w :
 h mod 4=1 -> routeGate d r h G -> emptySlots d r h G z t ->
 transfers depth (Pnx (dP d)) (sentAt d r h G) t C b w ->
 exists s,routeActions (dP d) (rowIn d r) h 3 a p z a p s /\
  transfers (S depth) (dP d) (rowIn d r (h+3)) s C b w.
Proof.
 intros H (F & L & B) (A & E & T) V.
 destruct (row_three d r h G z a p (fun u U=>F u ltac:(lia)) A E) as (s & W & J & Y & D).
 rewrite (row_slots d r h G H) in D.
 pose proof (row_view _ _ _ _ _ _ _ J D) as Z0. rewrite Y,T in Z0.
 assert (Cost:(4100<=feeAt d r h)%N).
 { pose proof (proj2 J) as O. rewrite Z0 in O. apply read_stock in O. exact (proj2 O). }
 pose proof (row_slots_paid d r (h+3) (F (h+3) ltac:(lia))) as Q.
 pose proof (proj1 (proj2 (proj1 (proj1 Q)))) as M.
 exists s. split;[exact (route_include _ _ _ _ _ _ _ _ _ _ W)|].
 rewrite Z0. exact (full_transfer _ d _ _ _ _ _ _ _ _ _ Q (proj1 (price_position d r (h+3) M)) Cost L B V).
Qed.
End lin3e627_transfer.

Module lin3e627_lift.
Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e565_seed lin3e566_core lin3e566_stream lin3e570_chain lin3e570_ready lin3e570_row lin3e583_block
 lin3e583_chain lin3e583_pass lin3e617_path lin3e627_arrive lin3e627_transfer.
Lemma parent_cut d r h z w a p depth C b t :
 RegA (dP d) -> (forall l,l<=S h -> routePaid d r l) -> overRow d r h z w ->
 transfers depth (Pnx (dP d)) (childClock d r h) w C b t ->
 exists s,routeActions (dP d) (rowIn d r) (thirdDate h) 3 a p z a p s /\
    transfers (S depth) (dP d) (rowIn d r (thirdDate h+3)) s C b t.
Proof.
 intros R F T V. unfold overRow in T.
 replace (thirdDate h) with (localDate (S h)) in * by (unfold thirdDate,localDate;lia).
 rewrite <-(route_sent d r h R F) in V.
 exact (before_transfer depth d r (localDate (S h)) (rowGap d r h) z a p w C b t
  ltac:(unfold localDate;symmetry;apply (Nat.mod_unique _ _ (2+h));lia)
  (route_gate d r h R (F h ltac:(lia)) (F (S h) ltac:(lia))) T V).
Qed.
Theorem reach_row ds P f z C g j t a p :
 callers ds P f z C g j t -> due ds (S j) ->
 exists q s,S (clockAt ds j+q)=clockAt ds (S j) /\
 routeActions P f (clockAt ds j) q a p z a p s /\
 transfers (length ds) P (f (clockAt ds j+q)) s C (g j) t.
Proof.
 intro A. induction A as [P f j t|d r xs z w C g j t R O X IH];intro D.
 - exists 0,t. cbn [clockAt]. rewrite Nat.add_0_r.
   split;[reflexivity|]. split;[repeat split|constructor].
 - destruct D as [L B]. destruct (IH B) as (q & s & E & Run & Step).
   rewrite <-E in L.
   destruct (route_chain d r (clockAt xs j) q z w a p a p s R
     (fun i I=>L i (le_S _ _ I)) O Run) as (v & First & Slots).
   destruct (parent_cut _ _ _ _ _ a p _ _ _ _ R L Slots Step) as (b & V & W).
   exists (4*q+3),b. cbn [clockAt length].
   split;[rewrite <-E;unfold thirdDate;lia|].
   replace (thirdDate (clockAt xs j)+(4*q+3)) with (thirdDate (clockAt xs j+q)+3)
     by (unfold thirdDate;lia).
   split;[|exact W]. refine (route_join _ _ _ (4*q) 3 _ _ _ _ _ _ _ _ _ First _).
   replace (thirdDate (clockAt xs j)+4*q) with (thirdDate (clockAt xs j+q)) by (unfold thirdDate;lia).
   exact V.
Qed.
End lin3e627_lift.

Module lin3e627_root.
Import lin3e223_place lin3e255_tick lin3e514_deficit lin3e525_tick lin3e540_touch lin3e546_gate lin3e549_bounds lin3e551_call lin3e551_path
 lin3e551_read lin3e555_age lin3e556_head lin3e558_root lin3e578_head lin3e583_call lin3e595_mass lin3e627_arrive lin3e627_transfer.
Theorem transfer_root ka u z depth C a w :
 6<=ka -> rootCall ka u z -> rootLimit ka (callDate u) ->
 transfers depth (upstairs ka) (ageBase ka u) (List.tl z) C a w ->
 transfers (S depth) (upperP ka) (atDate ka (callDate u)) z C a w.
Proof.
 intros K0 T L V. assert (K:6<=ka) by lia.
 pose proof (regular_call_gate _ _ _ K0 T L) as A.
 unfold rootGate in A. rewrite <-(proj1 (call_fields _ _ _ T)) in A.
 rewrite <-(regular_amount _ _ _ K T L) in V.
 pose proof (proj1 T) as R.
 pose proof R as (rs & G & a0 & f & t & Y & _). subst z.
 rewrite visible_row in A. destruct a0 as [g|],f as [gf|];try contradiction.
 destruct A as (E & B & i & h & k & Pay). subst G.
 pose proof (proj1 (root_exit _ _ _ _ _ _ _ K R)) as H.
 destruct (proj2 (exact_payments _ _ _ _ _ _ _ K R) L) as (M & F).
 rewrite <-H in Pay.
 unfold onCall,sight in V. rewrite visible_row in V.
 refine (full_transfer depth (root ka i h k) (atDate ka (callDate u)) rs g gf _ t C a w
   (conj (M i h k) (conj F (eq_trans H (root_out ka (callDate u) i h k (length rs))))) eq_refl B
   (proj1 (prior_pay _ _ _ _ Pay)) (proj1 (proj2 (prior_pay _ _ _ _ Pay))) _).
 change (transfers depth (upstairs ka)
    (further (upperP ka) (lastPaid (upperP ka) (atDate ka (callDate u)) rs) g gf) t C a w).
 rewrite H. exact V.
Qed.
End lin3e627_root.

Module lin3e633_edit.
Import List lin3e615_edit lin3e539_unwind lin3e520_gaps.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows.
Lemma refill_nonempty ds ss r t : refill ds ss r t<>[].
Proof. destruct ds,ss;discriminate. Qed.
Lemma pay_refill ds ss r t v :
 paidRows v (refill ds ss r t)=refill ds ss r (v+2).
Proof.
 assert (E:paidRows v (lin3e520_gaps.fresh t)=lin3e520_gaps.fresh (v+2)).
 { unfold lin3e520_gaps.fresh. replace (v+2-2) with v by lia. reflexivity. }
 revert ss r. induction ds as [|d ds IH];intros [|s ss] r;try exact E.
 cbn [refill]. rewrite paid_cons by apply refill_nonempty. rewrite IH. reflexivity.
Qed.
End lin3e633_edit.

Module lin3e640_quiet.
Import List lin3e582_flow lin3e41_tow lin3e570_row lin3e525_tick lin3e583_pass lin3e570_quiet lin3e551_read lin3e257_forget lin3e257_budget.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e230_cost.thirdGap lin3e288_reserve.save
 lin3e570_slots.sentAt lin3e570_slots.keptAt rowIn.
Lemma phase_inc d r v :
 phaseR v<3 -> phaseR (localNext d r v)=S (phaseR v).
Proof. destruct v as [[[i G] [a|]] [b|]];cbn [phaseR];intros;try lia;reflexivity. Qed.
Lemma quiet_steps d r h n z :
 (forall i,h<=i<h+n -> rowFund d r i) ->
 present d r h z -> phaseR (visible z)+n<=3 ->
 exists w,routeActions (dP d) (rowIn d r) h n false 0 z false 0 w /\
 present d r (h+n) w /\ List.tl w=List.tl z /\ phaseR (visible w)=phaseR (visible z)+n.
Proof.
 revert h z. induction n as [|n IH];intros h z F P L.
 - exists z. rewrite !Nat.add_0_r. split;[repeat split|exact (conj P (conj eq_refl eq_refl))].
 - destruct (row_quiet d r h z (F h ltac:(lia)) P ltac:(lia))
     as (a & V & T & E & U).
   pose proof (phase_inc d (rowIn d r h) (visible z) ltac:(lia)) as Y. rewrite <-U in Y.
   destruct (IH (S h) a (fun i I=>F i ltac:(lia)) T ltac:(lia)) as (w & Path & End & G & Z0).
   exists w. split.
   + exists false,0,a. exact (conj (ascendAt _ _ _ _ _ _ (rise_sound _ _ _ _ V)) Path).
   + replace (h+S n) with (S h+n) by lia. split;[exact End|]. split;[exact (eq_trans G E)|lia].
Qed.
End lin3e640_quiet.

Module lin3e643_recognize.
Import List lin3e27_geo lin3e39_link lin3e41_tow lin3e42_fast lin3e34_tr lin3e227_room lin3e288_reserve lin3e288_class lin3e549_field lin3e549_fee
 lin3e558_quiet lin3e566_stream lin3e570_chain lin3e570_row lin3e570_ready lin3e573_order lin3e583_block.
Lemma identify_input d r e s :
 (0<capital e s)%Z -> rowIn d r=rowIn e s ->
 r=s /\ dlam d=dlam e /\ dkap d=dkap e.
Proof.
 intros H E. pose proof (f_equal (fun f=>f 0) E) as B.
 change (r=s) in B. subst r. split;[reflexivity|].
 pose proof (f_equal (fun f=>f 1) E) as U.
 pose proof (f_equal (fun f=>f 2) E) as V.
 change (scG (dlam d) (dkap d) s=scG (dlam e) (dkap e) s) in U.
 change (scG (dlam d) (dkap d) (scG (dlam d) (dkap d) s)=
         scG (dlam e) (dkap e) (scG (dlam e) (dkap e) s)) in V.
 rewrite U in V. unfold scG in U,V. unfold capital,vL in H.
 assert (L:dlam d=dlam e).
 { apply (Z.mul_reg_r _ _ _ (not_eq_sym (Z.lt_neq _ _ H))). nia. }
 rewrite L in U. split;[exact L|lia].
Qed.
Lemma same_gap d e r j :
 dP d=dP e -> dlam d=dlam e -> dkap d=dkap e ->
 rowGap d r j=rowGap e r j /\ childClock d r=childClock e r.
Proof.
 intros P L C. unfold rowGap,paidGap,fromRow,trainAt,rowCore,cycleCore,childClock.
 rewrite P,L,C. split;reflexivity.
Qed.
Lemma replace_caller d r e s j z w :
 dP d=dP e -> rowIn d r=rowIn e s -> (0<capital e s)%Z ->
 RegA (dP d) -> routePaid e s j -> overRow d r j z w ->
 overRow e s j z w /\ childClock d r=childClock e s.
Proof.
 intros P F B R H [[A _] [V T]].
 destruct (identify_input d r e s B F) as (-> & L & C).
 destruct (same_gap d e s j P L C) as [G Y].
 rewrite P,L,C in A. rewrite G in V. rewrite P in R.
 split;[|exact Y]. split;[split;[exact A|]|exact (conj V T)].
 unfold stocked. rewrite V. change (B0of (dP e) (dM e)<=Z.of_N (rowGap e s j))%Z.
 apply large_B0;[exact R|exact (max_width e (route_lv _ _ _ H))|].
 pose proof (route_rich e s j R H) as Q. unfold rich in Q. lia.
Qed.
End lin3e643_recognize.

Module lin3e643_chain.
Import List lin3e41_tow lin3e20_zone lin3e570_row lin3e570_ready lin3e573_order lin3e617_path lin3e626_clock lin3e643_recognize lin3e617_lift
 lin3e514_deficit lin3e555_age lin3e221_loop.
Local Opaque rowIn childClock lin3e570_chain.overRow lin3e583_block.routePaid.
Fixpoint named (ds:chain) P f : Prop :=
 match ds with
 | []=> True
 | (d,r)::xs=>P=dP d /\ f=rowIn d r /\ (0<capital d r)%Z /\
    named xs (Pnx (dP d)) (childClock d r)
 end.
Lemma clock_same A B j : length A=length B -> clockAt A j=clockAt B j.
Proof. intro E. pose proof (caller_clock A j) as M. rewrite E in M. pose proof (caller_clock B j). lia. Qed.
Theorem identify_callers ds P f z C g j t :
 callers ds P f z C g j t -> forall es,
 length ds=length es -> named es P f -> due es j ->
 callers es P f z C g j t.
Proof.
 intro H. induction H as [P f j t|d r xs z w C g j t R O H IH];
  intros [|[e s] ys] Len N B;cbn [length] in Len;try discriminate.
 - constructor.
 - destruct N as (E & F & Pos & Next). destruct B as [U V].
   injection Len as Len. rewrite (clock_same xs ys j Len) in O.
   destruct (replace_caller d r e s _ _ _ E F Pos R (U _ (le_n _)) O) as [T A].
   rewrite E,F. rewrite E in R. rewrite <-E,<-A in Next.
   pose proof (IH ys Len Next V) as K. rewrite E,A in K.
   exact (oneCaller e s ys z w C g j t R T K).
Qed.
Local Opaque clockAt.
Theorem identify_pending n Fb R D P g j t c E :
 lin3e617_lift.pending n Fb R D P g j t c ->
 length D=length E -> named E (upstairs (level n)) (ageBase (level n)) -> due E j ->
 lin3e617_lift.pending n Fb R E P g j t c.
Proof.
 intros (z & A & B & C) L N U.
 exists z. rewrite <-(clock_same D E j L).
 exact (conj A (conj (identify_callers _ _ _ _ _ _ _ _ B E L N U) C)).
Qed.
End lin3e643_chain.

Module lin3e661_stack.
Import lin3e20_zone lin3e34_tr lin3e41_tow lin3e525_tick lin3e582_child.
Inductive repaid : nat -> nat -> Z -> list lev -> nat -> Z -> list lev -> list lev -> Prop :=
| bottom P r z : repaid 0 P r z P r z []
| row_back depth d r rs G g gf z C a w paid :
 let P:=dP d in let x:=lastPaid P r rs in
 readyRow d r rs G g gf ->
 repaid depth (Pnx P) (further P x g gf) z C a w paid ->
 repaid (S depth) P r (lvOf P (rs,G,Some g,Some gf)::z) C a w
   (lvOf P (afterCarry P r rs g)::paid).
End lin3e661_stack.

Module lin3e673_carry.
Import List lin3c9_glue lin3e41_tow lin3e103_asc lin3e230_cost lin3e257_gate lin3e257_div lin3r_round lin3e9_unit lin3e9_inv lin3e9_ret lin3e20_asc
 lin3e20_zone lin3e34_tr lin3e223_place lin3e277_balance lin3e280_gap lin3e525_tick lin3e582_child lin3e661_stack lin3e672_lean.
Local Opaque token thirdGap further bigToken.
Theorem parent_walk d r rs G g gf z R w T :
 let P:=dP d in let x:=lastPaid P r rs in
 readyRow d r rs G g gf ->
 walks (Pnx P) (further P x g gf) z R w T ->
 walks P r (lvOf P (rs,G,Some g,Some gf)::z) R
 (lvOf P (afterCarry P r rs g)::w) T.
Proof.
 intros P x H Child X Y s n S0 E B l F.
 destruct (route_child d r rs G g gf s n Y H S0 ltac:(fold P;lia))
   as (Bs & u & m & Labels & Ge & M & Path).
 destruct (child_arrival d r (length rs) G g gf u m (proj2 (proj2 (proj2 H))) M) as [J A].
 pose proof (proj2 (proj2 (proj1 H))) as L.
 change (x=outR d r (length rs)) in L.
 change (Z.of_N (Z.to_N (thirdGap P gf))-Z.of_N (bOf (S (Pnx P)) u)=
   further P (outR d r (length rs)) g gf)%Z in A.
 rewrite <-L in A.
 specialize (Child (Z.of_N (bigToken u m)) (Z.to_N (thirdGap P gf)) u m J eq_refl ltac:(lia)).
 rewrite N2Z.id in Child.
 destruct (Child (ls l (btoks Bs)) (FinS_ls l _ F)) as (Us & b & R0 & Run & Ge2 & V & Gap).
 exists (Us++Bs),b,R0. split.
 - refine (progress_trans _ _ _ _ (Path l (runsZ (Pnx P) z R)) _).
   unfold Walk in Run |- *. rewrite btoks_app,ls_app. exact Run.
 - split;[apply Forall_app;exact (conj Ge2 Ge)|]. split;[exact V|].
   rewrite gapsR_app,Gap,<-E,N2Z.id.
   pose proof (proj2 (proj2 M)) as Pay. rewrite <-L in Pay.
   change (Z.of_N (bigToken u m)=token P x g) in Pay.
   unfold afterCarry. fold x. rewrite <-Pay,N2Z.id.
   exact (restore_row _ _ _ _ _ _ (bigToken u m) (runsZ (Pnx P) w T) Labels).
Qed.
Theorem stack_walk depth P r z C a w paid R post T :
 repaid depth P r z C a w paid ->
 walks C a w R post T -> walks P r z R (paid++post) T.
Proof.
 intro H. induction H as [P r z|depth d r rs G g gf z C a w paid P x Ready H IH].
 - exact (fun X=>X).
 - intro Y. exact (parent_walk _ _ _ _ _ _ _ _ _ _ Ready (IH Y)).
Qed.
End lin3e673_carry.

Module lin3e729_quiet.
Import List lin3e582_flow lin3e41_tow lin3e570_row lin3e525_tick lin3e583_pass lin3e551_read lin3e257_budget lin3e257_forget lin3e570_quiet
 lin3e640_quiet.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e230_cost.thirdGap lin3e288_reserve.save
 lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper
 lin3e554_guard.upperValue lin3e437_six.secondD lin3e565_tail.thirdLength rowPrice rowFund lin3e550_first.firstPrice rowIn present.
Fixpoint advanceFields d r h n v :=
 match n with
 | 0=>v
 | S a=>advanceFields d r (S h) a (localNext d (rowIn d r h) v)
 end.
Lemma quiet_exact d r h n z :
 (forall i,h<=i<h+n -> rowFund d r i) ->
 present d r h z -> phaseR (visible z)+n<=3 ->
 exists w,routeActions (dP d) (rowIn d r) h n false 0 z false 0 w /\
 present d r (h+n) w /\ List.tl w=List.tl z /\ visible w=advanceFields d r h n (visible z).
Proof.
 revert h z. induction n as [|n IH];intros h z F P L.
 - exists z. rewrite !Nat.add_0_r. split;[repeat split|exact (conj P (conj eq_refl eq_refl))].
 - destruct (row_quiet d r h z (F h ltac:(lia)) P ltac:(lia))
     as (a & V & T & E & U).
   pose proof (phase_inc d (rowIn d r h) (visible z) ltac:(lia)) as Y. rewrite <-U in Y.
   destruct (IH (S h) a (fun i I=>F i ltac:(lia)) T ltac:(lia)) as (w & Path & End & G & Z0).
   exists w. split.
   + exists false,0,a. exact (conj (ascendAt _ _ _ _ _ _ (rise_sound _ _ _ _ V)) Path).
   + replace (h+S n) with (S h+n) by lia. split;[exact End|]. split;[exact (eq_trans G E)|]. rewrite Z0,U. reflexivity.
Qed.
End lin3e729_quiet.

Module lin3h09_side.
Import lin3e197_span lin3b2_rle lin3c3_marker lin3e25_body lin3h07_young.
Definition farSide (death:bool) (s g:nat) (tail:side) R : Prop :=
 if death then mk6 *> lin3e197_span.behind s g tail=den R 0inf
 else lin3m2_ahalf.WOv s *> [S0]^^g *> tail=den R 0inf.
Definition irrFar n Fb (death:bool) s g tail Q z c :=
 Fin tail /\ exists R, farSide death s g tail R /\ freeAtT n Fb R Q z c.
End lin3h09_side.

Module lin3h21_fail.
Import lin3e233_word lin3e107_cfold lin3e194_cut lin3e190_merge lin3e82_tok lin3m2_ahalf lin3e257_gate lin3b1_jump lin3s3_ret lin3e9_inv
 lin3e257_budget lin3e258_forecast lin3e276_trail lin3e276_enter lin3e277_rows lin3e280_gap lin3e20_asc lin3e230_cost lin3r_rules lin3e221_loop
 lin3e223_place lin3e41_tow lin3e224_rear lin3e582_path lin3e227_relay lin3e529_install lin3e281_clear lin3e20_zone lin3e279_rows lin3e9_ret
 lin3e197_span lin3b2_rle lin3c3_marker lin3r_round lin3t_round lin3e233_middle lin3e13_turn lin3e234_fall lin3e25_body lin3h05_origin lin3h07_young
 lin3h07_all lin3h08_back lin3h08_path lin3e233_pass lin3e233_train lin3e233_mark lin3e213_train lin3h09_down lin3h09_side lin3e93_sweep lin3h10_exit
 lin3e247_paid lin3e247_value lin3e249_guard lin3e249_room lin3e249_fall lin3e52_even lin3e213_contact.
Definition hit_any q p b v dst l Bs s m G :=
 let I:=atOdd q s G in let f:=3+z3 q p in
 let F:=FO q t1 in let U:=offset F s (N.to_nat G) in let j:=stopAt F U in let h:=remGap F U in
 let B:=mass F s (N.to_nat m) (N.to_nat G) in
 lin3e233_middle.middle q I /\
 exists a X amount,
 Rep (lin3e233_word.firstOdd q I) X (N.of_nat h) /\
 amount=(B-(cellsFN F j+h))+clS (lin3e233_word.firstOdd q I) X+h+olen1 (lastObj p (paidG p))+(b-paidG p) /\
 Z.of_N a=token5 f v (debt5 q p I b) amount /\
 (2<=a)%N /\
 dst=overflow3 l Bs (final5 (v+f)) a 0 0inf.
Local Transparent after_any.
Theorem hit_tail q p b v c l Bs s m G :
 scales3 q p -> scales5 (3+z3 q p) v -> (2*p4 p<=Z.of_nat b<=p4 (z3 q p))%Z ->
 after_any q p (paidG p) ([S0]^^(b-paidG p) *> fzV (S v) 0inf) c (ls l (btoks Bs)) s m G ->
 exists dst, c -[tm]->+ dst /\ hit_any q p b v dst l Bs s m G.
Proof.
 intros A K T (M & _ & W & Z & u & X & RX & R & -> & Balance).
 destruct (contact5 q p _ b W Z u (ls l (btoks Bs)) (fzV (S v) 0inf) A M T R) as (Ready & Step).
 assert (Band:within5 (size5 q p) (value (size5 q p) (debt5 q p (atOdd q s G) b))).
 { unfold value,debt5. rewrite Z.sub_add. exact (signal_band q p _ b A M (proj2 T)). }
 destruct (overflowV _ _ _ _ (ls l (btoks Bs)) K Band Ready) as (a' & Ge & Eq & End).
 eexists. split;[exact (evstep_progress_trans _ _ _ _ Step End)|].
 split;[exact M|].
 exists a',X,(full KE [] W u (N.to_nat Z+(b-paidG p))).
 split;[exact RX|]. split.
 - unfold full. rewrite Nat.add_assoc. exact (f_equal (fun x=>x+(b-paidG p)) Balance).
 - split;[exact Eq|]. split;[exact Ge|]. reflexivity.
Qed.
Local Opaque after_any.
Fixpoint hitten_any ds ss r s n l p b v0 dst {struct ds} : Prop :=
 match ds,ss with
 | d::tail,(rs,G,Some g,Some gf)::t=>
    let P:=dP d in let x:=outR d r (length rs) in
    let v:fields:=(length rs,G,Some g,Some gf) in
    exists Bs u m,
    left_labels P rs r s n Bs /\ ge2 Bs /\ measured_child P x g u m /\
    match tail with
    | []=>t=[] /\ hit_any (S (Pnx P)) p b v0 dst l Bs u m (Z.to_N (thirdGap P gf))
    | _::_=>hitten_any tail t (forecast d r v) u m (ls l (btoks Bs)) p b v0 dst
    end
 | _,_=>False
 end.
Local Opaque hit_any lin3e246_phase.stoppedOdd left_labels measured_child thirdGap.
Lemma rows_hit_any ds ss r s n l p b v c :
 scales3 (child_size ds) p -> scales5 (3+z3 (child_size ds) p) v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size ds) p))%Z ->
 crossed_any ds ss r s n l p (paidG p) ([S0]^^(b-paidG p) *> fzV (S v) 0inf) c ->
 exists dst, c -[tm]->+ dst /\ hitten_any ds ss r s n l p b v dst.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l H K B T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] u];try contradiction.
 destruct T as (Bs & a & m & X & Y & Z0 & T).
 destruct t as [|e t].
 - destruct T as (-> & T).
   destruct (hit_tail (S (Pnx (dP d))) p b v c _ _ _ _ _ H K B T) as (dst & Path & Sent).
   exists dst. split;[exact Path|]. exists Bs,a,m.
   exact (conj X (conj Y (conj Z0 (conj eq_refl Sent)))).
 - destruct (IH u _ _ _ _ H K B T) as (dst & Path & Sent).
   exists dst. split;[exact Path|]. exists Bs,a,m.
   exact (conj X (conj Y (conj Z0 Sent))).
Qed.
Theorem rows_tail_any ds ss r s n l Rt p b v c :
 scales3 (child_size ds) p -> scales5 (3+z3 (child_size ds) p) v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size ds) p))%Z ->
 mk6 *> lin3e197_span.behind (S (S p)) b (fzV (S v) 0inf)=den Rt 0inf ->
 stopped_rows ds ss r s n l Rt c ->
 exists dst, c -[tm]->+ dst /\ hitten_any ds ss r s n l p b v dst.
Proof.
 intros A K Band E T.
 pose proof (paidG_eq p) as U. pose proof (four_pos p) as P4.
 assert (Paid:paidG p<=b) by (clear - U P4 Band;lia).
 assert (E':mk6 *> lin3e197_span.behind (S (S p)) (paidG p) ([S0]^^(b-paidG p) *> fzV (S v) 0inf)=den Rt 0inf).
 { rewrite <-E. unfold lin3e197_span.behind. rewrite <-zsplit.
   replace (paidG p+(b-paidG p)) with b by lia. reflexivity. }
 destruct (rows_any ds ss r s n l Rt p (paidG p) _ c A (Z.eq_le_incl _ _ (eq_sym U)) E' T)
   as (mid & Run & Rows).
 destruct (rows_hit_any ds ss r s n l p b v mid A K Band Rows) as (dst & Path & Sent).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run Path)|exact Sent].
Qed.
Local Transparent hit_any.
Theorem restore_hit ds ss r s n l p b v0 dst :
 hitten_any ds ss r s n l p b v0 dst ->
 exists a Bs, (2<=a)%N /\ ge2 Bs /\
 dst=overflow3 l Bs (final5 (v0+(3+z3 (child_size ds) p))) a 0 0inf /\
 forall v R P, gapsR Bs ([S0]^^v *> den R 0inf)=
 [S0]^^(N.to_nat (bigToken s n-2)) *>
 denZ P (zoneT ds (cleared ds ss r (N.of_nat (v+2))) []) R.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] z];try contradiction.
 destruct T as (Bs & a & m & X & Y & M & T).
 destruct t as [|f t].
 - destruct T as (-> & Mid & a0 & X0 & amount & RepX & Am & Ya & Ge & ->).
   exists a0,Bs. refine (conj Ge (conj Y (conj eq_refl _))).
   intros v R P. unfold denZ. rewrite cleared_runs.
   replace v with (N.to_nat (N.of_nat (v+2)-2)) at 1 by lia.
   exact (restore_row _ _ _ _ _ _ _ _ X).
 - set (row:=(rs,G,Some g,Some gf)) in *.
   set (r':=forecast d r (brief row)).
   destruct (IH z r' a m (ls l (btoks Bs)) T) as (a0 & Us & Low & Ge & Run & A).
   exists a0,(Us++Bs). split;[exact Low|].
   split;[apply Forall_app;exact (conj Ge Y)|]. split.
   + unfold overflow3 in *. rewrite btoks_app,ls_app3. exact Run.
   + intros v R P. rewrite lin3e9_ret.gapsR_app,(A v R P).
     unfold denZ. rewrite !cleared_runs,(child_coin d r rs G g gf a m M).
     exact (restore_row _ _ _ _ _ _ (coin d r row) (rebuild (f::t) z r' (N.of_nat (v+2)) R) X).
Qed.
Local Opaque hit_any.
Lemma fin_blank : Fin 0inf.
Proof. exact (Fin_den []). Qed.
Theorem exit_fail_plan n Fb R Q d ds row t c p b v :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let f:=3+z3 (child_size (d::ds)) p in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p -> scales5 f v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size (d::ds)) p))%Z ->
 mk6 *> lin3e197_span.behind (S (S p)) b (fzV (S v) 0inf)=den R 0inf ->
 shortPath d ds row t rr ->
 freeAtT n Fb R Q (zoneT (d::ds) (row::t) []) c ->
 exists dst u x, c -[tm]->+ dst /\ carryData ka (17+8*Q+8) (S (S (2+2*Q))) u x /\
 hitten_any (d::ds) (row::t) rr u x (freeLeftT n Fb Q) p b v dst.
Proof.
 intros ka rr f E Size K Band Tail H F.
 destruct (path_stopT n Fb R Q d ds row t c E H F) as (mid & Path & u & x & C & Stop).
 destruct (rows_tail_any _ _ _ _ _ _ R p b v mid Size K Band Tail Stop) as (dst & Run & Fall).
 exists dst,u,x. exact (conj (progress_trans _ _ _ _ Path Run) (conj C Fall)).
Qed.
Theorem return_hit n Fb Q ds ss rr u x p b v c :
 let ka:=level n in let f':=final5 (v+(3+z3 (child_size ds) p)) in
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 carryData ka (17+8*Q+8) (S (S (2+2*Q))) u x ->
 hitten_any ds ss rr u x (freeLeftT n Fb Q) p b v c ->
 exists a R dst, (2<=a)%N /\
 lin3m2_ahalf.WOv f' *> [S0]^^0 *> 0inf=den R 0inf /\ c -[tm]->+ dst /\
 freeAtT n Fb R (S Q) (zoneT ds (cleared ds ss rr a) []) dst.
Proof.
 intros ka f' Young Room Carry Fall.
 destruct (restore_hit _ _ _ _ _ _ _ _ _ _ Fall) as (a & Bs & Low & Ge & -> & Gap).
 fold f' in Gap |- *.
 assert (Z1:Fin (lin3m2_ahalf.WOv f' *> [S0]^^0 *> 0inf)).
 { apply Fin_app. apply Fin_pow. exact fin_blank. }
 destruct Z1 as (R & U).
 exists a,R.
 specialize (Gap (N.to_nat a-2) R (upperP ka)). rewrite <-U in Gap.
 rewrite <-(lin3e13_turn.rs_tl0_rep (N.to_nat a-2) (lin3m2_ahalf.WOv f' *> [S0]^^0 *> 0inf)) in Gap.
 replace (N.of_nat (N.to_nat a-2+2)) with a in Gap by lia.
 destruct (shift_roomO true n Fb Q u x Bs (repeat Tp (S (N.to_nat a-2))) (lin3m2_ahalf.WOv f' *> [S0]^^0 *> 0inf) R _
    Young Room Carry Ge eq_refl Gap) as (last & Move & A).
 exists last. rewrite over_frozen by exact Low. rewrite left_true,free_true in *.
 exact (conj Low (conj U (conj Move A))).
Qed.
Theorem exit_fail_any n Fb Q d ds row t c p b v :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let f:=3+z3 (child_size (d::ds)) p in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p -> scales5 f v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size (d::ds)) p))%Z ->
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 shortPath d ds row t rr ->
 irrFar n Fb true (S (S p)) b (fzV (S v) 0inf) Q (zoneT (d::ds) (row::t) []) c ->
 exists a dst, (2<=a)%N /\ c -[tm]->+ dst /\
 irrFar n Fb false (final5 (v+f)) 0 0inf (S Q) (zoneT (d::ds) (cleared (d::ds) (row::t) rr a) []) dst.
Proof.
 intros ka rr f E Size K Band Young Room H (F & R & Far & Free).
 destruct (exit_fail_plan n Fb R Q d ds row t c p b v E Size K Band Far H Free)
   as (mid & u & x & Path & Carry & Fall).
 destruct (return_hit n Fb Q _ _ _ u x p b v mid Young Room Carry Fall)
   as (a & R' & dst & Low & Keep & Move & A).
 exists a,dst.
 refine (conj Low (conj (progress_trans _ _ _ _ Path Move) (conj fin_blank _))).
 exists R'. exact (conj Keep A).
Qed.
End lin3h21_fail.

Module lin3h89_step.
Import List Znumtheory Zpow_facts lin3e41_tow lin3e20_zone lin3e34_tr lin3e525_tick lin3h40_route.
Local Open Scope nat_scope.
Local Notation lv := lin3e34_tr.lvOf.
Local Opaque lin3e227_relay.balanceAt.
Lemma pay_one d1 r1 rs1 g1 gf1 (z:list lev) x :
 lin3h40_route.fullRoute d1 r1 rs1 g1 gf1 ->
 lin3e258_forecast.forecast d1 r1 (length rs1,lin3e525_tick.sixGap (dP d1),Some g1,Some gf1)=x ->
 lin3e661_stack.repaid 1 (dP d1) r1
  (lv (dP d1) (rs1,lin3e525_tick.sixGap (dP d1),Some g1,Some gf1)::z) (Pnx (dP d1)) x z
  [lv (dP d1) (lin3e525_tick.afterCarry (dP d1) r1 rs1 g1)].
Proof.
 intros A E. subst x. pose proof (lin3h40_route.route_ready _ _ _ _ _ A) as H1.
 refine (lin3e661_stack.row_back 0 d1 r1 rs1 _ g1 gf1 _ _ _ _ _ H1 _).
 rewrite (proj2 (proj2 (proj1 H1))). exact (lin3e661_stack.bottom _ _ _).
Qed.
End lin3h89_step.
