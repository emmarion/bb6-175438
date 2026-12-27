(* 31 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require Helper TM.
From L3 Require Import b2_to_e25_far2 c1_to_z09_fold d0_to_e12_ret d31_to_e16_pi e105_to_e107_skel e105_to_e707_train e110_to_h08_path
 e111_to_e612_bound e115_to_e362_gate e126_to_e402_gate e12_to_e17_bval e131_to_f44_vnil e138_to_e758_atom e17_to_f74_low e184_to_e227_upper
 e185_to_e650_third e206_to_e742_upper e208_to_e371_end e221_to_e613_wide e224_to_e483_uniform e227_to_e335_child e227_to_e610_mature
 e229_to_e233_mark e229_to_e549_four e232_to_e493_land e234_to_h08_back e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range
 e261_to_e355_merge e267_to_e581_range e269_to_e581_low e27_to_e28_merge e30_to_e40_chk e318_to_e675_turn e343_to_e695_law e38_to_e579_speed
 e394_to_e633_odd e398_to_e607_rise e39_to_w08_pow e409_to_h50_bridge e424_to_e581_prices e426_to_f44_endv e445_to_i49_final e472_to_e741_even
 e476_to_e683_wake e491_to_e706_join e493_to_e497_balance e516_to_e715_compare e51_to_e111_item e51_to_e93_frz e522_to_e566_weight e544_to_h24_row
 e547_to_h17_limit e549_to_i12_two e558_to_h89_step e565_to_exv_law e570_to_e617_path e573_to_e579_late e580_to_e581_gate e581_middle_to_words
 e583_to_e619_place e585_to_e684_depth e586_to_e762_edge e589_to_e622_adj e599_to_e688_lift e610_to_h07_all e630_to_e674_lift e644_to_e648_wide
 e645_to_e665_all e645_to_x17_dig e683_to_e758_ice e685_to_e687_link e714_to_x04_gap e74_to_e196_spill e83_to_e89_tokj e84_to_e714_step e84_to_zq_form
 e93_to_e612_life m1_to_m2_reent.
From L3 Require lin3e599_paid lin3e607_parent lin3e763_facts.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e601_depth.
Import lin3e549_bounds lin3e599_lift.
Local Opaque lin3e223_place.upperP lin3e227_relay.balanceAt lin3e582_path.shortPath lin3e366_train.valueD lin3e366_train.sizeD.
Definition returnDate depth q := callDate (Nat.iter depth parentDate q).
End lin3e601_depth.

Module lin3e602_step.
Lemma debit f t : (0<=t)%Z -> Z.to_nat (Z.of_nat f-t)<=f.
Proof. lia. Qed.
End lin3e602_step.

Module lin3e606_drive.
Import lin3r_rules lin3r_round lin3b2_rle lin3c3_marker lin3e203_ret lin3e20_zone lin3e216_room lin3e221_loop lin3e223_place lin3e299_loose
 lin3e306_contact lin3e306_descend lin3e306_gap lin3e359_return lin3e371_end lin3e371_row lin3e41_tow lin3e476_step lin3e491_instances lin3e521_scale
 lin3e525_relay lin3e526_path lin3e529_room lin3e532_budget lin3e537_drive lin3e539_limit lin3e539_unwind lin3e540_touch lin3e9_inv lin3e398_chain
 lin3e240_guard lin3e93_sweep lin3e602_drive lin3e606_debit.
Local Opaque power p4 reward.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem marked_drive n Fb Q ds ss C x v c p bare j f :
 let i:=reserve_at bare j in
 let ka:=level n in let r:=atDate ka Q in let e:=dbHeight C p in
 roomAt n Q -> spacing C p -> e+3<=i ->
 drives (upperP ka) ds ss r C x v ->
 measured n Fb bare j f Q false p (zoneT ds ss [loose C v]) c ->
 exists b dst,b<=f /\ b mod 4=f mod 4 /\ c -[tm]->+ dst /\
 measured n Fb bare j b (S Q) true e (refill ds ss r (Z.to_nat (reward C p x v))) dst.
Proof.
 intros i ka r e Reset Space Budget D0 (Money & R & Eq & F).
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
 pose proof (debt_nonnegative (PEof C) p (lin3e306_gap.deficit C x h)
    ltac:(unfold scales4;clear - U L;lia) (proj2 Band)) as Nonneg.
 exists b,dst. split;[clear - Cost Nonneg;lia|].
 split;[exact (gap_mod _ _ _ Cost (fresh_mod _ _ _))|]. split.
 - exact (progress_trans _ _ _ _ Move (evstep_progress_trans _ _ _ _ Run Path)).
 - split;[exact (Pay b Balance)|]. exists T. split;[exact Store|].
   change (Z.of_nat y=reward C p x v) in Token. rewrite <-Token,Nat2Z.id. exact Out.
Qed.
End Far.
End lin3e606_drive.

Module lin3e606_visit.
Import lin3r_rules lin3e221_loop lin3e223_place lin3e476_step lin3e491_instances lin3e532_budget lin3e540_touch lin3e582_step lin3e602_drive
 lin3e227_relay lin3e529_join lin3e529_rows lin3e540_visit lin3e561_visit lin3e578_move lin3e582_flow lin3e525_relay lin3e602_step lin3e606_debit
 lin3e606_drive.
Local Opaque lin3e203_ret.power lin3e93_sweep.p4 lin3e539_limit.reward balanceAt quote.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem marked_visit n Fb bare u f Q a p z b e w c :
 let k:=level n in let i:=reserve_at bare u in
 roomAt n Q -> e+3<=i ->
 routeAt (upperP k) (atDate k Q) a p z b e w ->
 measured n Fb bare u f Q a p z c ->
 exists g dst,g<=f /\ g mod 4=f mod 4 /\ c -[tm]->+ dst /\ measured n Fb bare u g (S Q) b e w dst.
Proof.
 intros k i Room Credit V. destruct V as [db p z w A|d ds row ss p a b j e D Stop Scale|
    ds ss C x v p Scan Space].
 - intros (M & R & Eq & F).
   rewrite (same_request k Q) in A.
   destruct (lin3e578_move.free_up n Fb R Q z w c Room F A) as (s & Y & X).
   exists f,s. split;[lia|]. split;[reflexivity|]. split;[exact Y|]. split;[exact M|].
   exists R. exact (conj Eq X).
 - intros (Money & R & Store & F).
   pose proof (short_grows j p) as G.
   destruct (spend _ _ _ _ G Credit Money) as [Funds Next].
   rewrite (same_request k Q) in Stop |- *.
   destruct (path_stop _ _ _ _ _ _ _ _ _ D Stop F) as (mid & A & H).
   destruct (restore_all n Fb R Q a b p f (right_at bare u) mid Room Scale Store
     (right_finite bare u) Funds H) as (Paid & dst & T & B & Eq & Out).
   exists (Z.to_nat (Z.of_nat f-snd (quote a b (balanceAt k (20+8*Q) (3+2*Q)) p))),dst.
   split.
   + apply debit. exact (proj1 (proj2 Paid)).
   + split;[exact (back_mod _ _ _ _ _ Funds Paid)|]. split;[exact (progress_trans _ _ _ _ A B)|].
     split;[exact (credit_back _ _ _ _ _ _ _ G Money Paid)|].
     exists T. exact (conj Eq Out).
 - exact (marked_drive n Fb Q ds ss C x v c p bare u f Room Space Credit Scan).
Qed.
End Far.
End lin3e606_visit.

Module lin3e606_run.
Import lin3r_rules lin3e221_loop lin3e223_place lin3e476_step lin3e540_touch lin3e602_drive lin3e583_pass lin3e583_start lin3e525_depth lin3e525_relay
 lin3e606_visit.
Local Opaque lin3e203_ret.power lin3e93_sweep.p4 lin3e539_limit.reward lin3e227_relay.balanceAt lin3e529_rows.quote.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem marked_run n Fb bare u f Q q a p z b e w c :
 let k:=level n in let I:=reserve_at bare u in
 (0<q -> lin3e525_relay.roomAt n (Q+q-1)) -> e+3<=I ->
 routeActions (upperP k) (atDate k) Q q a p z b e w ->
 measured n Fb bare u f Q a p z c ->
 exists g dst,g<=f /\ g mod 4=f mod 4 /\ c -[tm]->* dst /\ measured n Fb bare u g (Q+q) b e w dst.
Proof.
 revert f Q a p z c. induction q as [|q IH];intros f Q a p z c k I L Cap A Y.
 - destruct A as (-> & -> & ->). rewrite Nat.add_0_r. exists f,c.
   exact (conj (le_n _) (conj eq_refl (conj (evstep_refl _ _) Y))).
 - destruct A as (g & h & t & V & F).
   pose proof (route_steps _ _ _ _ _ _ _ _ _ _ F) as H.
   specialize (L ltac:(lia)).
   pose proof (earlier_room n Q (Q+S q-1) ltac:(lia) L) as R.
   destruct (marked_visit n Fb bare u f Q a p z g h t c R ltac:(lia) V Y)
     as (f1 & s & U & R1 & D & E).
   replace (Q+S q) with (S Q+q) in L |- * by lia.
   destruct (IH f1 (S Q) g h t s (fun _=>L) Cap F E) as (f2 & dst & W & R2 & P & B).
   exists f2,dst. split;[lia|]. split;[exact (eq_trans R2 R1)|]. split;[|exact B].
   eapply evstep_trans;[|exact P]. apply progress_evstep. exact D.
Qed.
End Far.
End lin3e606_run.

Module lin3e607_seed.
Import lin3r_rules lin3e137_cnt lin3e216_room lin3e221_blocks lin3e221_loop lin3e223_cycle lin3e228_loop lin3e359_return lin3e366_join lin3e368_origin
 lin3e369_depth lin3e36_res lin3e371_drain lin3e371_lift lin3e371_row lin3e476_step lin3e491_instances lin3e491_slot lin3e494_front lin3e500_price
 lin3e502_date lin3e502_tower lin3e525_bridge lin3e540_entry lin3e91_chain lin3e96_ind lin3e607_train lin3e607_rise lin3e602_seed lin3e607_joinv
 lin3e93_sweep.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem tag_seed n src bare q lim :
 let ka:=level n in
 6<=ka -> tag28 n (Fb1R (S n)) (right_at bare q) (3*p4 (reserve_at bare q))%Z lim src ->
 exists h j c,within lim h /\ src -[tm]->+ c /\ measuredSeed n bare q h j c.
Proof.
 intros ka K Input.
 destruct (le_dec 20 ka) as [H|H].
 - destruct (tag_rise _ _ _ _ _ _ K Input)
      as (j & h & Max & ([Y Hi] & Cost) & A & _ & s & m & C & V & P).
   destruct (store_train (throughD ka (depthD ka)) h (right_at bare q)
       j (right_finite bare q)) as (R & Stored & Eq).
   fold ka in P. rewrite (Eq ka) in P.
   exists h,j. eexists. split;[exact Max|]. split;[exact P|].
   split;[exact (conj Y Hi)|]. split;[exact (first_credit _ _ _ Cost)|].
   exists R. split;[exact Stored|].
   unfold freeAt. fold ka.
     assert (D:0<first_date ka) by (unfold first_date;apply Nat.div_str_pos;lia).
     rewrite (proj2 (Nat.ltb_lt _ _) D).
     split;[exact A|]. exists s,m. exact (conj C (conj V eq_refl)).
 - assert (Limit:ka<=19) by lia. clear H.
   destruct Input
    as (f & W & s & x & u & v & j & h & Max & (Far & _) & _ & C & Sm & Band & (V & Cost & Val & _) & Path).
   set (R:=right_at bare q) in *. set (z:=depthD ka). set (E:=throughD ka z).
   assert (J:3<=j).
   { pose proof (compare_p4 1 (S E) ltac:(lia)) as H. change (4<=p4 (S E))%Z in H.
     fold ka z E in V. clear - V H. lia. }
   assert (I:i0K ka+4<=firstIndex false 14).
   { change (i0K ka+4<=28). unfold i0K. pose proof (Nat.Div0.mul_div_le ka 2). lia. }
   assert (L:2*fourMore 14<=cntA (S n) false)
     by (pose proof (kL_ge (S n));unfold cntA,fourMore;destruct (Nat.even (S n));lia).
   pose proof (proj2 (bounds20 ka K) Limit) as B.
   pose proof (window_checks ka 20 3 5 ltac:(lia) B) as Check.
   pose proof (window_both ka false 18 20 3 5 ltac:(unfold firstIndex,origin in *;lia) eq_refl B) as Fits.
   assert (A:pairBase ka false 14+10<=pairBase ka false 18+10)
    by (unfold pairBase,firstIndex,origin;lia).
   assert (S0':stripe ka 26 5=blocks ka 26 5).
   { change (i0K ka+4<=28) in I. eapply stripe_blocks;[lia|lia|exact Fits|].
     unfold pairBase,firstIndex,origin. lia. }
   fold ka z E in Path. rewrite S0' in Path.
   destruct (lift_token n false 14 _ 20 3 (Lres (S n) (Fb1R (S n))) (trainE E h R) u v j
     I eq_refl L Fits A (proj1 (Check 0 ltac:(lia))) (proj1 (Check 1 ltac:(lia))) C J)
     as (dst & Q & Next).
   destruct (store_train E h R j (right_finite bare q)) as (Rt & Stored & Eq). rewrite (Eq ka) in Next.
   exists h,j,dst. split;[exact Max|]. split;[exact (progress_trans _ _ _ _ Path Q)|].
   split.
   + split;[exact V|]. rewrite Val. exact (train_price _ _ _ _ _ K Sm Band).
   + split.
     * apply first_credit. eapply Z.le_trans;[|exact Cost]. apply Z.sub_le_mono_r. exact Far.
     * exists Rt. split;[exact Stored|]. unfold freeAt. fold ka. rewrite (proj2 (Nat.ltb_ge _ _) (proj2 (correct_date ka 0) ltac:(lia))).
       exact Next.
Qed.
End Far.
End lin3e607_seed.

Module lin3e607_prefix.
Import lin3r_rules lin3e91_chain lin3e221_loop lin3e368_regular lin3e407_stack lin3e607_parent lin3e606_gate lin3e473_tower lin3e476_step
 lin3e602_seed lin3e607_stack lin3e607_joinv lin3e607_train lin3e607_seed.
Local Opaque lin3e93_sweep.p4 right_at.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem marked_opening n bare q gd rho src :
 lin3e606_gate.LevelInv n bare q gd rho src ->
 exists f j c,f<=gd /\ f mod 4=rho /\ src -[tm]->+ c /\ measuredSeed n bare q f j c.
Proof.
 intros (N & _ & (_ & Fit & _) & Room & Start & _ & ->).
 assert (K:6<=level n) by (unfold level;lia).
 destruct (enough_depth _ _ Fit) as (B & T).
 destruct (budget_start _ _ B) as (A & F).
 pose proof (initial_parent (S n) (Fb1R (S n)) gd (right_at bare q) _
   (Z.of_nat gd,(Z.of_nat gd mod 4)%Z) src A Room (conj (Z.le_refl _) eq_refl) Start) as P.
 assert (M:1<=S n) by lia.
 pose proof (regular_four_more_tag _ _ _ _ _ _ M P) as U.
 pose proof (regular_stack_law_tag _ _ _ _ _ _ M F U) as S0.
 pose proof (preserve_odd (S n) _ _ _ _ _ K S0) as O.
 pose proof (preserve_saved (S n) _ _ _ _ _ K B O) as V.
 pose proof (preserve_join n _ _ _ _ _ K V) as J.
 pose proof (preserve_return n _ _ _ _ _ K T J) as E.
 destruct (tag_seed n src bare q _ K E) as (f & j & c & L & R).
 exists f,j,c. destruct L as [U1 V1]. split;[exact (proj2 (Nat2Z.inj_le _ _) U1)|].
 split;[|exact R]. apply Nat2Z.inj. rewrite !Nat2Z.inj_mod. exact V1.
Qed.
End Far.
End lin3e607_prefix.

Module lin3e622_gate.
Import List lin3e592_base lin3e591_tests lin3e592_limit lin3e592_room lin3s7_blk lin3e591_affine lin3e592_bounds lin3e9_inv lin3e592_word lin3e581_low
 lin3e581_words lin3e270_range lin3e581_range lin3e592_space lin3e581_prices lin3e580_sound lin3e93_sweep lin3e622_adj lin3e41_tow lin3e584_row.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lamT p4.
Lemma next_word k z u y a d b q :
 let h:=testWidth k z u in
 (lock z u<=k)%nat -> companion a d -> -2<=b<=1 -> a=5*b ->
 Z.of_N y=b*adjacentHit k z u+(d-19*b)+q*mZ h ->
 okW (lowW y h).
Proof.
 intros h H C B A E. pose proof (base_room z u) as D.
 apply (credit_full y z u k a d (b*adjacent z u) H).
 - unfold smallShift. destruct C as [[-> ->]|[[-> ->]|[-> ->]]];
    (split;[lia|split;[lia|intros [v V];lia]]).
 - split;[apply Z.divide_mul_r,adjacent_div|pose proof (adjacent_size z u);nia].
 - assert (L:(k<=S h)%nat) by (unfold h,testWidth;lia).
   destruct (quad_div _ _ L) as [w W]. rewrite (p4_eq (S h)) in W. fold (mZ h) in W.
   exists (b*(5*basePart (rowIndex z)+30*adjacent z u)+15*q*w).
   pose proof (adjacent_affine k z u ltac:(lia)) as G.
   rewrite E,W,A. unfold seedValue.
   replace (15*(b*adjacentHit k z u+(d-19*b)+q*(w*p4 k))) with
    (b*(15*adjacentHit k z u)+15*(d-19*b)+15*q*(w*p4 k)) by ring.
   rewrite G. ring.
 - intros r R. exact (shifted_clear a d k (rowIndex z) y (seedWidth (rowIndex z)) r ltac:(lia) ltac:(unfold rowIndex;lia)
    C ltac:(unfold seedWidth;lia) R).
Qed.
Local Open Scope N_scope.
Lemma next_last k z u y h :
 Z.of_N y=adjacentHit k z u -> 8*y<4^N.of_nat (S h) ->
 ((y+1) mod 64=44 \/ (y+1) mod 64=12) /\ (4^N.of_nat (S h)-(2*y+2)) mod 4=0.
Proof.
 intros E U.
 assert (R:y mod 64=43 \/ y mod 64=11).
 { destruct (adjacent_suffix k z u) as [R|R];[left|right];apply N2Z.inj;
   rewrite N2Z.inj_mod,E;exact R. }
 pose proof (N.div_mod y 64 ltac:(lia)) as V.
 split.
 - rewrite N.Div0.add_mod by lia. destruct R as [-> | ->];[left|right];reflexivity.
 - rewrite Nat2N.inj_succ,N.pow_succ_r' in U |- *.
   symmetry. destruct R;[apply (N.mod_unique _ _ (4^N.of_nat h-32*(y/64)-22))|
   apply (N.mod_unique _ _ (4^N.of_nat h-32*(y/64)-6))];lia.
Qed.
Lemma next_words k z u y :
 let h:=testWidth k z u in let M:=4^N.of_nat (S h) in let a:=M-(2*y+2) in
 (lock z u<=k)%nat -> Z.of_N y=adjacentHit k z u -> 8*y<M -> 2<=y ->
 okW (lowW (y+5) h) /\ okW (lowW a h) /\ okW (lowW (a-4) h).
Proof.
 intros h M a H E U L.
 assert (D:Z.of_N M=mZ h) by apply powN.
 assert (B:a+2*y+2=M) by (unfold a;lia).
 fold h in D. split.
 - apply (next_word k z u _ 5 24 1 0 H (or_introl (conj eq_refl eq_refl)) ltac:(lia) eq_refl).
   fold h. lia.
 - split.
   + apply (next_word k z u _ (-10) (-40) (-2) 1 H
       (or_intror (or_introl (conj eq_refl eq_refl))) ltac:(lia) eq_refl). fold h. lia.
   + apply (next_word k z u _ (-10) (-44) (-2) 1 H
       (or_intror (or_intror (conj eq_refl eq_refl))) ltac:(lia) eq_refl). fold h. lia.
Qed.
Definition nextCert k z u :=
 let P:=dP (profile k z) in
 exists a h t, roomAt k h /\
 allGate (2*S P+2) a h t (Z.to_N (adjacentHit k z u mod mZ h))=true.
Theorem adjacent_test k z u :
 (lock z u<=k)%nat -> nextCert k z u.
Proof.
 intro H. set (i:=rowIndex z). set (h:=testWidth k z u).
 exists h,h,0%nat. split;[exact (proj1 (test_room k z u H))|].
 set (y:=Z.to_N (adjacentHit k z u)).
 destruct (adjacent_size_hit k z u H) as [L U]. fold i h in L,U.
 assert (E:Z.of_N y=adjacentHit k z u) by (unfold y;rewrite Z2N.id;lia).
 assert (B:Z.of_N (4^N.of_nat (S h))=mZ h) by apply powN.
 rewrite p4_eq in U. fold (mZ h) in U.
 rewrite Z.mod_small by lia. fold y.
 assert (T:8*y<4^N.of_nat (S h)) by lia.
 destruct (next_last k z u y h E T) as [A D].
 destruct (next_words k z u y H E T ltac:(lia)) as (F & G & J).
 destruct (width_margin k z u H) as ([W R] & V & _).
 fold h i in W,R,V.
 assert (Q:Z.of_N (4^N.of_nat h)=p4 h) by (rewrite p4_eq;apply powN).
 change (allGate (childN k i) h h 0 y=true).
 apply (both_prices (childN k i) h h y);try assumption;unfold childN in *;lia.
Qed.
End lin3e622_gate.

Module lin3e622_formula.
Import List lin3e592_base lin3e493_match lin3e622_adj lin3e622_gate lin3e591_hit lin3e229_hit lin3e267_law lin3e35_kap lin3e38_lvl lin3e550_first
 lin3e568_cut lin3e570_row lin3e581_range lin3e584_plan lin3e584_row lin3e588_cost lin3e591_price lin3e9_inv lin3e41_tow lin3e581_paid lin3e573_order.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lamT lin3e93_sweep.p4 hitY markFactor target mZ lin3e591_orbit.impulse profile amount.
Definition openingY k z u t :=
 let d:=profile k z in let r:=amount k z in
 hitY (dP d) (rowPrice d r u) (rowPrice d r (S u)) t.
Theorem adjacent_formula k x y z u h t :
 (60<=k)%nat -> firstPrice k x -> firstThird k x y ->
 (2*S h<=P0K k)%nat -> (h<PL k 2)%nat -> (z<=k)%nat -> linked k z ->
 openingY k z u t mod mZ h=adjacentHit k z u mod mZ h.
Proof.
 intros K X Y J H Z0 V.
 destruct (profile_ok k z K Z0) as [D R].
 destruct (marker_formula k x y z u (u/2) h K X Y J H Z0 V
    ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia)) as [q Q].
 destruct (marker_formula k x y z (S u) (S u/2) h K X Y J H Z0 V
    ltac:(pose proof (Nat.Div0.mul_div_le (S u) 2);lia)) as [p B].
 destruct (window_multiple k h (rowIndex z) ltac:(lia) ltac:(lia)) as [w W].
 destruct (combine_markers _ _ _ t _ _ _ _ _ _ _ _ (proj1 R) W Q B) as [a A].
 unfold valueAt in A.
 pose proof (adjacent_shape k z u) as F. symmetry. apply (cancel15 _ _ _ a).
 unfold openingY,rowPrice. unfold adjacent,bill in F. lia.
Qed.
Theorem adjacent_admts k x y z u t :
 (60<=k)%nat -> firstPrice k x -> firstThird k x y ->
 (z<=k)%nat -> linked k z -> (lock z u<=k)%nat ->
 0<=openingY k z u t -> accepts (dP (profile k z)) (openingY k z u t).
Proof.
 intros K X Y Z0 L Lock B.
 destruct (adjacent_test k z u Lock) as (a & h & v & [H W] & G).
 rewrite <-(adjacent_formula k x y z u h t K X Y H W Z0 L) in G.
 exists a,h,v.
 assert (Q:Z.to_N (openingY k z u t mod mZ h)=(Z.to_N (openingY k z u t) mod 4^N.of_nat (S h))%N).
 { apply N2Z.inj. rewrite N2Z.inj_mod,N2Z.inj_pow,nat_N_Z.
   rewrite !Z2N.id by (try exact B;apply Z.mod_pos_bound,mZ_pos). reflexivity. }
 rewrite Q in G. exact G.
Qed.
End lin3e622_formula.

Module lin3e623_top.
Import List lin3e41_tow lin3e570_row lin3e42_fast lin3e565_tail lin3e521_scale lin3e38_lvl lin3e20_zone lin3e572_depth lin3e583_depth lin3e578_four
 lin3e573_guard lin3e550_first lin3e584_row lin3e584_plan lin3e597_cut lin3e583_four lin3e598_fund lin3e597_height lin3e598_path lin3e570_tune
 lin3e583_pass lin3e599_bill lin3e583_five lin3e572_start lin3e615_leaf lin3e583_block lin3e570_ready lin3e537_cross lin3e623_chain lin3e623_lift
 lin3e622_link lin3e570_slots lin3e573_scan.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma calls_leaf f d r n p I v :
 5<=dP d -> RegA (dP d) -> spacing (dP d) p ->
 rowFund d r 0 -> initialBill d r -> (forall i,i<=3 -> routePaid d r i) ->
 dP f=Pnx (dP d) -> RegA (dP f) -> loneAdmission f (childClock d r 0) ->
 21<=n -> routeStart d r I n p v ->
 callPlan (dP f) (childClock d r) (fun y=>sentAt d r 5 (N.of_nat y))
   (rowDataOf d r n p) v 4 (dbHeight (dP d) p) (dvHeight (dP d) p) 0 (dP d).
Proof.
 intros U R S0 B F L E K X H [N _].
 destruct (row_contact d r p v R S0 B N) as (u & Y & A & Q).
 destruct (route_first d r p u U R S0 F Y Q) as (z & w & W & D & V & O & J & T).
 split;[exact H|]. exists z,w. split.
 - exact (route_include _ _ _ _ _ _ _ _ _ _
    (row_join (dP d) (rowIn d r) 0 1 3 _ _ _ _ _ _ _ _ _ A W)).
 - split;[exact V|]. split;[exact J|]. intros y M.
   exact (first_caller d r y f _ R E K X L M
      (paid_slots d r z w y R (route_lv d r 0 (L 0 ltac:(lia))) M D O T)).
Qed.
End lin3e623_top.

Module lin3e683_fold.
Import lin3e17_val lin3e126_foldz lin3e131_foldw lin3e51_sweepv lin3e683_rank lin3e683_item lin3e44_reach lin3e233_pass lin3e426_train lin3e626_kind
 lin3e136_foldv.
Local Opaque lin3e93_sweep.vmk lin3e93_sweep.vtrain lin3e93_sweep.vend vendV vfrzW lin3e133_foldv.vfrzV rank.
Fixpoint countItems xs :=
 match xs with []=>0 | x::ys=>itemCount x+countItems ys end.
Theorem sweep_rank xs : forall s t,vsweepV s xs=Some t ->
 rank s+countItems xs<=rank t<=rank s+2*countItems xs+5*length xs.
Proof.
 induction xs as [|x xs IH];intros s t H;cbn [vsweepV] in H.
 - injection H as <-. cbn [countItems length]. lia.
 - destruct (vitemV s x) as [u|] eqn:E;[|discriminate].
   pose proof (item_rank _ _ _ E). pose proof (IH _ _ H). cbn [countItems length]. lia.
Qed.
Inductive rearItem (p:nat) : suffixKind -> vitem -> Prop :=
| trainItem b : rearItem p DeathTrain (VW (WO (ZO (lastObj p b))))
| bItem g : rearItem p PlainB (VW (WO (ZO (OB (S p) g))))
| vItem g : rearItem p FrozenV (VV (S p) g).
Theorem rear_matches p a x :
 rearItem p a x -> itemV x 0inf=suffix a p /\ S p<=itemCount x.
Proof.
 intros [b|g|g];split.
 - exact (eq_sym (tail_blank p b)).
 - cbn [itemCount objectCount lastObj]. rewrite dtsN_length. lia.
 - cbn [itemV itemW objZ objsV suffix]. rewrite zeros_blank. reflexivity.
 - cbn [itemCount objectCount]. lia.
 - cbn [itemV suffix]. rewrite zeros_blank. reflexivity.
 - cbn [itemCount]. lia.
Qed.
Local Transparent rank.
End lin3e683_fold.

Module lin3e684_fund.
Import lin3e221_loop lin3e373_cost lin3e476_step lin3e573_guard lin3e584_plan lin3e596_reserve lin3e605_dispatch lin3e618_range lin3e681_scale
 lin3e584_space lin3e476_entries lin3e371_tower lin3e502_close lin3e684_depth lin3e683_rank lin3e683_fold lin3e136_foldv.
Local Opaque lin3e35_kap.P0K altitude lin3e597_height.contactHeight reserve_at countItems inRange nextHeight.
Definition longReserve m t u :=
 let k:=level m in let e:=reserve_at t u in
 reserve_fits m t u /\ 64<=u /\ nextHeight k+3<=e /\
 (forall z,z<=k-8 -> altitude k z+3<=e) /\
 (forall g,~inRange k t u g).
End lin3e684_fund.

Module lin3e684_advance.
Import lin3r_rules lin3e221_loop lin3e476_step lin3e606_gate lin3e684_fund lin3e608_fold lin3e681_map lin3e618_gap lin3e618_stamp lin3e599_paid.
Local Opaque lin3e35_kap.P0K lin3e584_plan.altitude lin3e597_height.contactHeight reserve_at lin3e683_fold.countItems lin3e605_dispatch.inRange
 lin3e573_guard.nextHeight lin3e93_sweep.p4 lin3e136_foldv.vsweepV mass lin3e683_rank.rank longReserve lin3e502_close.reserve_fits outDigit outGap
 restored LevelInv entryGap lin3e626_kind.suffix.
Definition afterSweep m t u T I dst :=
 let g:=outGap m t u T I in
 Z.of_nat g=entryGap m t u T I /\
 LevelInv m t u g (outDigit t T I) dst /\
 longReserve m t u /\ restored m (reserve_at t u) dst.
End lin3e684_advance.

Module lin3e684_sweep.
Import lin3e221_loop lin3e476_step lin3e681_scale lin3e683_rank lin3e683_fold lin3e684_fund lin3e608_fold lin3e123_tg lin3e206_toll lin3e136_foldv
 lin3e93_sweep.
Local Opaque lin3e35_kap.P0K lin3e584_plan.altitude lin3e597_height.contactHeight reserve_at countItems lin3e605_dispatch.inRange
 lin3e573_guard.nextHeight p4 vsweepV mass rank longReserve lin3e502_close.reserve_fits.
Inductive endTests (m T:nat) (I:Z) (u:nat) : bool -> sst -> Prop :=
| endsM h :
 h<=1 -> (12*Z.of_nat u+3<=I+Z.of_nat h*p4 (S u))%Z ->
 (credit m+3*p4 (reserve_at false u)<=
    Z.of_nat T+I+p4 (S u)-4*Z.of_nat u-1)%Z ->
 endTests m T I u false (KV,[h],u,I)
| endsF c r :
 Nat.odd m=true -> (1<=c)%Z ->
 (credit m+12*Z.of_nat u+12<=p4 (u-17))%Z ->
 fitsT (K1,[],u,I) ((K1,0,u,r),c) ->
 endTests m T I u true (K1,[],u,I).
End lin3e684_sweep.

Module lin3e687_row.
Import lin3e41_tow lin3e521_scale lin3e583_depth lin3e584_row lin3e584_plan lin3e584_space lin3e588_cost lin3e642_pay lin3e550_first lin3e573_guard
 lin3e597_cut lin3e641_early lin3e686_chain lin3e578_four lin3e601_four lin3e687_link.
Local Opaque lin3e35_kap.P0K altitude amount visits_left.
Definition dbAt k z := dbHeight (dP (profile k z)) (altitude k z).
Lemma funded_links k I x y z :
 6<=k -> firstPrice k x -> thirdLimit k x y -> z+6<=k ->
 altitude k z+3<=I ->
 forall t,t<z -> routeLink I (fundedPlan k y t) (fundedPlan k y (S t)).
Proof.
 intros K X Y Z0 C t L. pose proof (altitude_mono k (S t) z L) as M.
 destruct (Nat.eq_dec t 0) as [->|T].
 - apply (first_link k (k-7));try lia.
   exact (proj2 (third_room k (k-7) x y ltac:(lia) X Y)).
 - set (a:=k-6-S t).
   pose proof (full_link k t (S a) I K ltac:(lia) ltac:(unfold a;lia)
     (ready_all k t (S a) K ltac:(lia) ltac:(unfold a;lia)) ltac:(lia)) as G.
   rewrite shrink_left in G.
   replace (fundedPlan k y t) with (rowAt k t (visits_left (S a)));[exact G|].
   destruct t;[lia|]. unfold fundedPlan,a. replace (k-6-S t) with (S (k-6-S (S t))) by lia.
   reflexivity.
Qed.
Lemma combined_links k I x y z :
 let rows:=prependRows k x (fundedPlan k y) in
 6<=k -> firstPrice k x -> thirdLimit k x y -> z+6<=k ->
 altitude k z+3<=I ->
 forall t,t<S (S z) -> routeLink I (rows t) (rows (S t)).
Proof.
 intros rows K X Y L C. pose proof (altitude_mono k 0 z (Nat.le_0_l _)) as H.
 change (nextHeight k<=altitude k z) in H.
 pose proof (first_links k x y I K X Y ltac:(lia)) as F.
 intros [|[|t]] T.
 - exact (F 0 ltac:(lia)).
 - pose proof (F 1 ltac:(lia)) as G.
   change (routeLink I (lin3e572_real.thirdData k x) (fourthData k y)) in G.
   rewrite <-(initial_plan k y 0 0) in G. exact G.
 - exact (funded_links k I x y z K X Y L C t ltac:(lia)).
Qed.
End lin3e687_row.

Module lin3e687_plan.
Import lin3e20_zone lin3e41_tow lin3e521_scale lin3e584_row lin3e584_plan lin3e371_end lin3e596_reserve lin3e601_depth lin3e687_row.
Local Opaque lin3e35_kap.P0K altitude amount lin3e642_pay.visits_left lin3h17_e546_gate.rootLimit lin3e606_gate.LevelInv.
Definition touchDate z := returnDate (S (S z)) 4.
Lemma touch_prices k z :
 dbAt k z=altitude k z+2*dP (profile k z)+5 /\
 altitude k (S z)=dbAt k z+4*dP (profile k z)+12.
Proof.
 pose proof (successive_height (dP (profile k z)) (altitude k z)) as E.
 change (altitude k (S z)=altitude k z+6*dP (profile k z)+17) in E.
 unfold dbAt,dbHeight,endHeight,PEof. lia.
Qed.
End lin3e687_plan.

Module lin3e687_range.
Import lin3e20_zone lin3e476_step lin3e565_seed lin3e584_plan lin3e584_space lin3e573_guard lin3e596_reserve lin3e687_row lin3e605_dispatch
 lin3e605_split lin3e401_scale lin3e514_deficit lin3e618_range lin3e687_plan lin3e93_sweep.
Local Opaque lin3e35_kap.P0K altitude amount lin3e642_pay.visits_left lin3h17_e546_gate.rootLimit lin3e606_gate.LevelInv p4 dbAt.
Definition fitsDepth k z bare q gd :=
 let e:=altitude k (S z) in
 dbAt k z+3<=reserve_at bare q /\ q<=sizeLimit bare e /\
 (Z.of_nat gd<=p4 (e-3))%Z.
Lemma depth_conditions k z bare q gd :
 fitsDepth k z bare q gd ->
 64<=q-2 /\ far_scale (altitude k (S z)) (farSize bare q).
Proof.
 intros (P & Q & _). destruct (touch_prices k z) as [D E].
 pose proof (altitude_mono k 0 z (Nat.le_0_l _)) as L.
 change (nextHeight k<=altitude k z) in L.
 destruct (reserve_prices k) as [A B]. unfold thirdSize,upstairs,Pnx in B.
 unfold reserve_at in P. unfold sizeLimit in Q. unfold far_scale,farSize.
 destruct bare;repeat split;lia.
Qed.
End lin3e687_range.

Module lin3e688_back.
Import lin3r_rules lin3e605_split lin3e221_loop lin3e223_place lin3e476_step lin3e540_touch lin3e41_tow lin3e233_mark lin3e366_train lin3e224_rear
 lin3e394_rows lin3e526_path lin3e91_chain lin3e401_scale lin3e233_train lin3e584_plan lin3e582_path lin3e525_relay lin3e525_bridge lin3e529_room
 lin3e279_rows lin3b2_rle lin3e610_shift lin3e13_turn lin3r_round lin3e612_all lin3e615_edit lin3e529_join lin3e621_rows lin3e621_exit lin3e620_light
 lin3e20_zone lin3e42_fast lin3e584_row lin3e687_row lin3e687_plan lin3e93_sweep.
Local Opaque bigToken carryData lin3e281_clear.cleared zoneT freeAt exitRear atDate level altitude lin3e597_height.contactHeight.
Section Far. Context {ic:lin3e476_step.Far}.
Lemma depth_profile k z ds :
 6<=k -> sizeD (child_size ds) (dbAt k z-2)=altitude k (S z) ->
 RegA (dP (profile k z)) /\ child_size ds=S (Pnx (dP (profile k z))).
Proof.
 intros K H. split;[exact (regA_PL k (S (S (rowIndex z))) ltac:(lia))|].
 destruct (touch_prices k z) as [E D]. unfold sizeD,z3 in H. unfold Pnx. lia.
Qed.
Theorem bounded_at z n bare j Q p b c d ds row ss u x :
 let k:=level n in let r:=atDate k Q in
 let e:=sizeD (child_size (d::ds)) (p-2) in let Rt:=right_at bare j in
 let w:=newRows (d::ds) (row::ss) r p in
 6<=k -> p=dbAt k z -> e=altitude k (S z) ->
 roomAt n Q -> 64<=j-2 -> far_scale e (farSize bare j) ->
 (Z.of_nat b<=p4 (z3 (child_size (d::ds)) (p-2)))%Z ->
 shortPath d ds row ss r -> scales3 (child_size (d::ds)) (p-2) ->
 carryData k (20+8*Q+8) (S (S (3+2*Q))) u x ->
 crossed_rows (d::ds) (row::ss) r u x (freeLeft n (Fb1R (S n)) Q) p b Rt c ->
 exists R v last,snd (exitRear bare j e (b mod 4))=den R 0inf /\
 exitBand j e v /\ c -[tm]->+ last /\
 freeAt n (Fb1R (S n)) R (S Q) (paidRows v w) last.
Proof.
 intros k r e Rt w K E Alt Room Min Size Top Short Scale Carry Rows.
 destruct (depth_profile k z (d::ds) K ltac:(rewrite <-E;exact Alt)) as [Reg Width].
 pose proof (short_light _ _ _ _ _ _ Reg Width Short) as Light.
 destruct (restore_paid _ _ _ _ _ _ _ _ bare j c Scale Min Size Top Light Rows)
   as ((R & F) & v & Bs & dst & Low & Price & Ge & Run & Exit & Gap).
 specialize (Gap R (upperP k)). rewrite <-F in Gap.
 assert (B:exitBand j e v) by exact Price.
 exists R,v. unfold w,newRows. rewrite (change_token _ _ _ _ _ _ _ Short).
 destruct Exit as [(tail & Eq & D)|D].
 - rewrite Eq in Gap. replace v with (v+2-2) in Gap at 1 by lia.
   destruct (shift_room n (Fb1R (S n)) Q u x Bs (v+2) tail R _
     Room Carry Ge ltac:(lia) Gap) as (last & Path & A).
   rewrite D in Run. exists last. exact (conj F (conj B (conj (progress_trans _ _ _ _ Run Path) A))).
 - rewrite <- (lin3e13_turn.rs_tl0_rep v _) in Gap.
   destruct (shift_room_word n (Fb1R (S n)) Q u x Bs (repeat Tp (S v)) _ R _
      Room Carry Ge eq_refl Gap) as (last & Path & A).
   rewrite D in Run. exists last. exact (conj F (conj B (conj (progress_trans _ _ _ _ Run Path) A))).
Qed.
End Far.
End lin3e688_back.

Module lin3e688_leaf.
Import lin3e41_tow lin3e565_seed lin3e565_tail lin3e570_row lin3e583_depth lin3e583_four lin3e583_block lin3e584_row lin3e584_plan lin3e642_pay
 lin3e42_fast lin3e686_room lin3e550_first lin3e597_cut lin3e641_early lin3e686_chain lin3e687_link lin3e572_step lin3e537_cross lin3e687_row
 lin3e570_ready lin3e566_weight lin3e623_top lin3e623_lift lin3e570_slots.
Local Opaque lin3e35_kap.P0K altitude amount visits_left.
Definition rowClock k z := childClock (profile k z) (amount k z).
Definition sendAt k z y := sentAt (profile k z) (amount k z) 5 (N.of_nat y).
Definition rowCap k y z := match z with 0=>thirdLength y | S _=>visits_left (k-6-z) end.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx
 lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ lin3e516_order.odd_at
 lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span lin3e584_row.profile.
Lemma child_admts k z : 6<=k -> z+7<=k ->
 loneAdmission (profile k (S z)) (rowClock k z 0).
Proof.
 intros K L. set (a:=k-7-z).
 assert (A:rowClock k z=rowIn (profile k (S z)) (amount k (S z))).
 { destruct (profile_next k z) as (_ & D & E).
   unfold rowClock,rowIn,childClock,childTerm. rewrite D,E.
   change (amount k (S z)) with (nextBase (profile k z) (amount k z)).
   reflexivity. }
 rewrite A. change (loneAdmission (profile k (S z)) (amount k (S z))).
 destruct (full_link k (S z) a _ K ltac:(lia) ltac:(unfold a;lia)
   (ready_all k (S z) a K ltac:(lia) ltac:(unfold a;lia)) (le_n _))
   as (_ & _ & _ & _ & _ & _ & F & _). exact F.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx
 lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ lin3e516_order.odd_at
 lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span lin3e584_row.profile.
Lemma caller_data k x y z :
 let d:=profile k z in let r:=amount k z in
 6<=k -> firstPrice k x -> thirdLimit k x y -> z+7<=k ->
 21<=rowCap k y z /\ rowFund d r 0 /\ initialBill d r /\ (forall i,i<=3 -> routePaid d r i).
Proof.
 intros d r K X Y L.
 set (a:=k-7-z).
 pose proof (left_enough a) as H.
 assert (U:21<=visits_left (S a)) by (rewrite last_age;unfold thirdDate;lia).
 assert (B:21<=rowCap k y z).
 { unfold rowCap. destruct z.
   - exact (Nat.le_trans _ _ _ U (proj2 (third_room k a x y ltac:(unfold a;lia) X Y))).
   - replace (k-6-S z) with (S a) by (unfold a;lia). exact U. }
 split;[exact B|].
 assert (R:routeLink (altitude k (S z)+3) (fundedPlan k y z) (fundedPlan k y (S z))).
 { exact (funded_links k _ x y (S z) K X Y ltac:(lia) (le_n _) z (Nat.lt_succ_diag_r _)). }
 destruct R as (_ & _ & _ & _ & _ & _ & F & I & G & _).
 split;[exact F|]. split;[exact I|]. intros i W. apply G.
 change (i<=visits_left (k-6-S z)). replace (k-6-S z) with a by (unfold a;lia). lia.
Qed.
Theorem depth_leaf k x y z I v :
 let d:=profile k z in let f:=profile k (S z) in
 6<=k -> firstPrice k x -> thirdLimit k x y -> z+7<=k ->
 routeFrom (fundedPlan k y z) I v ->
 callPlan (dP f) (rowClock k z) (sendAt k z) (fundedPlan k y z) v 4
   (dbAt k z) (altitude k (S z)) 0 (dP d).
Proof.
 intros d f K X Y L V.
 destruct (caller_data k x y z K X Y L) as (H & A & F & B).
 assert (R:RegA (dP d)) by exact (regA_PL k (S (S (rowIndex z))) ltac:(lia)).
 exact (calls_leaf f d (amount k z) (rowCap k y z) (altitude k z) I v
    ltac:(pose proof (proj1 (proj1 R));lia) R (proj1 (reserve_space k z K ltac:(lia)))
    A F B (proj1 (profile_next k z)) (regA_PL k (S (S (rowIndex (S z)))) ltac:(lia))
    (child_admts k z K L) H V).
Qed.
End lin3e688_leaf.

Module lin3e688_plan.
Import lin3e41_tow lin3e221_loop lin3e476_step lin3e584_row lin3e584_plan lin3e584_space lin3e550_first lin3e573_guard lin3e597_cut lin3e686_chain
 lin3e599_lift lin3e687_row lin3e578_four lin3e546_gate lin3e596_reserve lin3e602_seed lin3e614_tower lin3e615_root lin3e623_root lin3e687_plan
 lin3e688_leaf lin3e688_lift.
Local Opaque lin3e35_kap.P0K altitude amount lin3e642_pay.visits_left dbAt rowClock sendAt duration.
Section Far. Context {ic:lin3e476_step.Far}.
Definition localAsk z := Nat.iter (S (S z)) parentDate 4.
Definition resumeDepth k z :=
 resumesThree (dP (profile k (S z))) (rowClock k z) (sendAt k z)
   k (localAsk z) (S (S z)) (dP (profile k z)).
Theorem depth_plan n bare u f j c z :
 let k:=level n in let i:=reserve_at bare u in
 6<=k -> z+7<=k -> measuredSeed n bare u f j c -> dbAt k z+3<=i ->
 exists x,firstPrice k x /\ S (localAsk z)+2*duration (S (S z))<=x /\
 rootLimit k (touchDate z) /\
 plans k j (localAsk z) (dbAt k z) (altitude k (S z)) (resumeDepth k z).
Proof.
 intros k i K L A C. destruct (reserve_prices k) as [M N].
 pose proof (proj1 (touch_prices k z)) as H.
 pose proof (altitude_mono k 0 z (Nat.le_0_l _)) as G.
 change (nextHeight k<=altitude k z) in G.
 destruct (seed_origin n bare u f j c K ltac:(fold k i;lia) A) as (O & B & x & X & R).
 fold k i in X,R.
 destruct (regular_limit k x ltac:(lia) X) as (y & Y & _).
 destruct (stack_projection (dP (profile k (S z))) (rowClock k z) (sendAt k z) i
   (prependRows k x (fundedPlan k y)) (S (S z)) _
   (combined_links k i x y z K X Y ltac:(lia) ltac:(lia)) R) as (v & V & F).
 pose proof (F 4 _ _ _ _ (depth_leaf k x y z i v K X Y L V)) as P.
 rewrite Nat.add_0_r in P.
 exists x. split;[exact X|]. split;[exact (proj1 P)|].
 exact (prepare_three _ _ _ k j x (localAsk z) _ _ _ _ K X O B P).
Qed.
End Far.
End lin3e688_plan.

Module lin3e688_route.
Import lin3r_rules lin3e605_split lin3e221_loop lin3e223_place lin3e476_step lin3e540_touch lin3e91_chain lin3e401_scale lin3e584_plan lin3e525_relay
 lin3e525_bridge lin3b2_rle lin3e612_all lin3e615_edit lin3e582_flow lin3e602_drive lin3e615_cross lin3e688_back lin3e687_row lin3e621_exit
 lin3e93_sweep.
Local Opaque bigToken lin3e224_rear.carryData lin3e281_clear.cleared lin3e41_tow.zoneT freeAt exitRear lin3e529_join.newRows p4 altitude
 lin3e597_height.contactHeight paidRows.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem paid_route t n bare j f Q z w c :
 let k:=level n in let p:=dbAt k t in let e:=altitude k (S t) in
 6<=k -> roomAt n Q -> 64<=j-2 -> far_scale e (farSize bare j) ->
 (Z.of_nat f<=p4 (e-3))%Z -> p+3<=reserve_at bare j ->
 measured n (Fb1R (S n)) bare j f Q true p z c ->
 routeAt (upperP k) (atDate k Q) true p z false e w ->
 exists R v last,snd (exitRear bare j e (f mod 4))=den R 0inf /\
 exitBand j e v /\ c -[tm]->+ last /\
 freeAt n (Fb1R (S n)) R (S Q) (paidRows v w) last.
Proof.
 intros k p e K Room Min Size Top P M V.
 destruct (forward_plan _ _ _ _ _ _ _ _ _ _ P M V)
    as (_ & s & Path & d & ds & row & ss & u & x & A & B & E & W & C & Rows).
 rewrite E in Size,Top. rewrite drop_height in Top.
 destruct (bounded_at t n bare j Q p f s d ds row ss u x K eq_refl
   (eq_sym E) Room Min Size Top A B C Rows) as (R & v & last & F & L & T & At).
 exists R,v,last. rewrite E,W. exact (conj F (conj L (conj (progress_trans _ _ _ _ Path T) At))).
Qed.
End Far.
End lin3e688_route.

Module lin3e688_entry.
Import lin3r_rules lin3e221_loop lin3e525_depth lin3e540_entry lin3e548_count lin3e584_plan lin3e607_prefix lin3e606_gate lin3e606_run lin3e612_all
 lin3e615_edit lin3e227_start lin3e525_bridge lin3e91_chain lin3b2_rle lin3e687_row lin3e687_range lin3e687_plan lin3e621_exit lin3e550_first
 lin3e688_plan lin3e688_route lin3e614_tower lin3e93_sweep.
Local Opaque lin3e597_height.contactHeight altitude p4 dbAt touchDate exitRear duration.
Section Far. Context {ic:lin3e476_step.Far}.
Definition resumedAt n bare q rho t last :=
 let k:=level n in let e:=altitude k (S t) in
 exists R v w x, snd (exitRear bare q e rho)=den R 0inf /\
 exitBand q e v /\ resumeDepth k t w /\ firstPrice k x /\
 S (localAsk t)+2*duration (S (S t))<=x /\
 freeAt n (Fb1R (S n)) R (S (touchDate t)) (paidRows v w) last.
Theorem paid_entry_depth n bare q gd rho src t :
 let k:=level n in
 LevelInv n bare q gd rho src -> t+7<=k -> fitsDepth k t bare q gd ->
 exists dst,src -[tm]->+ dst /\ resumedAt n bare q rho t dst.
Proof.
 intros k A L D. destruct (depth_conditions _ _ _ _ _ D) as [Min Size].
 destruct D as [H [_ Cap]].
 assert (K:7<=k) by lia.
 destruct (marked_opening _ _ _ _ _ _ A) as (f & j & c & U & M & P & Seed).
 destruct (depth_plan n bare q f j c t (PeanoNat.Nat.lt_le_incl _ _ K) L Seed H) as (x & X & Hours & Bound & z & w & T & V & G).
 pose proof (proj2 (ceiling_count n (touchDate t) ltac:(fold k;lia) Bound)) as Room.
 set (p:=dbAt k t) in *. set (e:=altitude k (S t)) in *.
 destruct (marked_run n (Fb1R (S n)) bare q f 0 (touchDate t) true (firstHeight k) (zStart k j)
    true p z c (fun _=>earlier_room n (0+touchDate t-1) (S (touchDate t)) ltac:(lia) Room) H T (proj2 Seed))
    as (b & s & B & Digit & Run & Money).
 assert (Top:(Z.of_nat b<=p4 (e-3))%Z) by
    exact (Z.le_trans _ _ _ (proj1 (Nat2Z.inj_le _ _) (Nat.le_trans _ _ _ B U)) Cap).
 destruct (paid_route t n bare q b (touchDate t) z w s (PeanoNat.Nat.lt_le_incl _ _ K)
    (earlier_room n _ _ (Nat.le_succ_diag_r _) Room) Min Size Top H Money V)
    as (R & v & last & F & Y & Path & Free).
 rewrite Digit,M in F. exists last. split.
 - exact (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ P Run) Path).
 - exists R,v,w,x. exact (conj F (conj Y (conj G (conj X (conj Hours Free))))).
Qed.
End Far.
End lin3e688_entry.

Module lin3e689_digits.
Import List lin3e9_inv lin3e41_tow lin3e42_fast lin3e579_speed lin3e270_range lin3e267_law lin3e581_range lin3e568_cut lin3e550_first lin3e584_row
 lin3e584_plan lin3e568_lead lin3e585_origin lin3e585_age lin3e570_row lin3e229_hit lin3e581_paid lin3e622_scan lin3e272_residue lin3e581_gate
 lin3e622_first lin3e622_formula lin3e687_link lin3e686_pay lin3e645_wide lin3e592_limit lin3e592_base lin3e597_cut.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e570_ready.childClock profile amount hitY hitValue.
Lemma initial_accept k z :
 let d:=profile k z in let r:=amount k z in
 6<=k -> 1<=z -> z+6<=k ->
 (0<=initialHit d r)%Z -> accepts (dP d) (initialHit d r).
Proof.
 intros d r K W L X.
 pose proof (ready_all k z (k-6-z) K W ltac:(lia)) as (_ & V0 & Link).
 pose proof (proj1 (positive_row k z K ltac:(lia))) as D.
 destruct (le_dec (lock z 0) k) as [U|U].
 { assert (K0:60<=k) by (pose proof (base_room z 0);lia).
   destruct (first_price k ltac:(lia)) as (x & A & _).
   destruct (lin3e597_cut.regular_limit k x ltac:(lia) A) as (y & Y & _).
   assert (B:firstThird k x y) by
     (apply (strict_limit k x y ltac:(lia) A Y);pose proof (far_price k x K0 A);lia).
   rewrite (first_prices d r D) in X |- *.
   exact (adjacent_admts k x y z 0 _ K0 A B ltac:(lia) Link U X). }
 set (i:=rowIndex z) in *. set (j:=childH k i) in *.
 destruct (all_width k z K ltac:(lia)) as [H J].
 assert (Width:S j<=digits i).
 { pose proof (speed_room z) as A. unfold lock in U. change (speed (S (rowIndex z))*1<=k -> False) in U.
   unfold j,childH,span,digits,i. unfold rowIndex in *. lia. }
 assert (M:forall v,(rowPrice d r v mod mZ j=residue k j i)%Z).
 { intros v. apply (paid_residue k i (rowClass z) (span k i) 0 0 0 r v j ltac:(lia) H D V0).
   exact (Nat.le_trans _ _ _ Width (Nat.le_add_l _ _)). }
 assert (E:(initialHit d r mod mZ j=bill k i mod mZ j)%Z).
 { rewrite first_prices by exact D.
   rewrite <-hit_closed by exact (proj1 (regA_PL k (S (S i)) ltac:(lia))).
   exact (collision_residue k i j _ _ _ ltac:(lia) H J (M 0) (M 1)). }
 assert (Y:(Z.to_N (bill k i mod mZ j)=(Z.to_N (initialHit d r) mod 4^N.of_nat (S j)))%N).
 { rewrite <-E. apply N2Z.inj. rewrite N2Z.inj_mod,N2Z.inj_pow,nat_N_Z.
   rewrite !Z2N.id by (try exact X;apply Z.mod_pos_bound,mZ_pos). reflexivity. }
 exists j,j,0. rewrite <-Y. exact (bill_gate k i ltac:(clear - K;lia) ltac:(unfold i,rowIndex;(clear - W;lia))).
Qed.
End lin3e689_digits.

Module lin3e721_fund.
Import lin3e221_loop lin3e373_cost lin3e476_step lin3e573_guard lin3e584_plan lin3e596_reserve lin3e618_range lin3e584_space lin3e476_entries
 lin3e371_tower lin3e502_close lin3e683_rank lin3e683_fold lin3e684_fund lin3e136_foldv.
Local Opaque lin3e35_kap.P0K altitude lin3e597_height.contactHeight reserve_at countItems lin3e605_dispatch.inRange nextHeight lin3e93_sweep.p4
 vsweepV lin3e608_fold.mass lin3e606_gate.LevelInv lin3e618_gap.entryGap lin3e626_kind.suffix.
Definition funded m t u :=
 longReserve m t u /\ altitude (level m) 1+3<=reserve_at t u.
Lemma reserve_depth m t u z :
 let k:=level m in 8<=k -> 1<=z -> k-8<=z ->
 altitude k z+80<=reserve_at t u -> funded m t u.
Proof.
 intros k K Z0 D L. pose proof (altitude_mono k 0 z ltac:(lia)) as F.
 change (nextHeight k<=altitude k z) in F.
 pose proof (altitude_mono k 1 z Z0) as G.
 destruct (reserve_prices k) as [A B].
 pose proof (jump_formula k) as J. fold (jump_at k) in J.
 pose proof (tower_formula k) as T.
 assert (U:reserve_at t u<=u).
 { destruct t;[rewrite <-reserve_true|rewrite <-reserve_false];lia. }
 unfold funded,longReserve,reserve_fits. fold k. split;[|lia].
 split;[repeat split;lia|]. split;[lia|]. split;[lia|]. split.
 - intros i H. pose proof (altitude_mono k i z ltac:(lia)). lia.
 - intros g H. apply range_test in H.
   destruct H as (_ & E & _). unfold sizeLimit in E. fold k in E. lia.
Qed.
Lemma price_from_rank m z xs s kind hd u I :
 let k:=level m in 8<=k -> 1<=z -> k-8<=z ->
 altitude k z+100<=rank s+countItems xs ->
 vsweepV s xs=Some (kind,hd,u,I) -> forall t,funded m t u.
Proof.
 intros k K H D L E t. apply (reserve_depth m t u z K H D). fold k.
 pose proof (proj1 (sweep_rank _ _ _ E)) as B.
 cbn [rank] in B.
 destruct t;[rewrite <-reserve_true|rewrite <-reserve_false];destruct kind;lia.
Qed.
End lin3e721_fund.

Module lin3e740_test.
Import lin3e476_entries lin3e123_tg lin3e206_toll lin3e105_skel lin3e684_sweep lin3e111_marg lin3e714_reserve lin3e714_train lin3e707_cost
 lin3e93_sweep.
Local Opaque lin3e35_kap.P0K lin3e584_plan.altitude lin3e597_height.contactHeight lin3e476_step.reserve_at lin3e683_fold.countItems
 lin3e605_dispatch.inRange lin3e573_guard.nextHeight p4 lin3e136_foldv.vsweepV lin3e608_fold.mass lin3e683_rank.rank lin3e606_gate.LevelInv
 lin3e618_gap.entryGap lin3e626_kind.suffix.
Definition paidEnd m u := (credit m<=p4 (u-16))%Z.
End lin3e740_test.

Module lin3e762_ten.
Import List lin3e514_deficit lin3e555_age lin3e643_chain lin3e762_edge.
Local Opaque lin3e584_plan.amount lin3e584_plan.altitude lin3e584_row.profile lin3e41_tow.dP lin3e20_zone.Pnx lin3e636_base.clockState
 lin3e640_stop.atTen lin3e570_row.rowIn lin3e626_kind.payBand lin3e626_kind.suffix.
Definition FrameGuard k z D :=
 length D=S (S (S z)) /\ named D (upstairs k) (ageBase k) /\ priceGuard k D z.
End lin3e762_ten.

Module lin3e763_chain.
Import List lin3e41_tow lin3e565_seed lin3e570_row lin3e583_block lin3e584_row lin3e584_plan lin3e642_pay lin3e550_first lin3e597_cut lin3e686_chain
 lin3e572_depth lin3e570_ready lin3e573_order lin3e643_chain lin3e642_call lin3e572_real lin3e555_age lin3e514_deficit lin3e20_zone lin3e643_named
 lin3e687_row lin3e617_path.
Local Opaque altitude profile amount firstPrice lin3e565_tail.thirdLength visits_left routePaid.
Fixpoint leaders k z : chain :=
 match z with
 | 0=>[(lin3e572_depth.desc (secondData k 0),lin3e572_depth.base (secondData k 0));
       (lin3e572_depth.desc (thirdData k 0),lin3e572_depth.base (thirdData k 0))]
 | S b=>leaders k b++[(profile k b,amount k b)]
 end.
Definition windowRows k z := leaders k (S z).
Lemma window_length k z : length (windowRows k z)=S (S (S z)).
Proof.
 induction z as [|z IH];[reflexivity|].
 change (length (windowRows k z++[(profile k (S z),amount k (S z))])=S (S (S (S z)))).
 rewrite length_app,IH. cbn [length]. lia.
Qed.
Lemma name_tail ds P f d r e u :
 named (ds++[(d,r)]) P f ->
 ((0<capital d r)%Z -> Pnx (dP d)=dP e /\ childClock d r=rowIn e u /\ (0<capital e u)%Z) ->
 named ((ds++[(d,r)])++[(e,u)]) P f.
Proof.
 induction ds as [|[v w] ds IH] in P,f |- *; intros (A & B & C & L) K.
 - destruct (K C) as (M & N & R).
   exact (conj A (conj B (conj C (conj M (conj N (conj R I)))))).
 - exact (conj A (conj B (conj C (IH _ _ L K)))).
Qed.
Lemma time_tail D d r j : clockAt (D++[(d,r)]) j=clockAt D (thirdDate j).
Proof.
 induction D as [|v D IH];[reflexivity|]. cbn [app clockAt]. rewrite IH. reflexivity.
Qed.
Lemma due_tail D d r j :
 due D (thirdDate j) -> (forall i,i<=j -> routePaid d r i) ->
 due (D++[(d,r)]) j.
Proof.
 induction D as [|[v w] D IH];intros H L.
 - exact (conj L I).
 - cbn [app due]. rewrite time_tail. exact (conj (proj1 H) (IH (proj2 H) L)).
Qed.
Theorem window_ready k z a : k=z+a+7 ->
 named (windowRows k z) (upstairs k) (ageBase k) /\ due (windowRows k z) (visits_left a).
Proof.
 induction z as [|z IH] in a |- *;intro E.
 - exact (conj (frame_named k ltac:(lia)) (full_frame k a ltac:(lia))).
 - destruct (IH (S a) ltac:(lia)) as [N Due].
   destruct (first_price k ltac:(lia)) as (x & X & _).
   destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
   pose proof (funded_links k _ x y (S (S z)) ltac:(lia) X Y ltac:(lia) (le_n _)) as L.
   pose proof (L z ltac:(lia)) as A. pose proof (L (S z) ltac:(lia)) as B.
   unfold fundedPlan in A,B.
   replace (k-6-S z) with (S a) in A,B by lia.
   replace (k-6-S (S z)) with a in B by lia.
   split.
   + apply (name_tail (leaders k z) _ _ (profile k z) (amount k z) (profile k (S z)) (amount k (S z)) N).
     exact (next_name _ _ _ A (ltac:(change (1<=visits_left (S a));pose proof (left_enough (S a));lia))).
   + rewrite last_age in Due.
     exact (due_tail _ _ _ _ Due (link_paid _ _ _ B)).
Qed.
End lin3e763_chain.

Module lin3e763_prices.
Import List lin3e583_four lin3e584_row lin3e642_pay lin3e550_first lin3e641_early lin3e537_cross lin3e635_stream lin3e640_stop lin3e642_clock
 lin3e637_depth lin3e762_ten lin3e762_edge lin3e617_path lin3e763_chain lin3e619_join.
Local Opaque lin3e584_plan.altitude profile lin3e584_plan.amount firstPrice lin3e565_tail.thirdLength visits_left lin3e583_block.routePaid windowRows
 loneAdmission lastPrices initialBill.
Lemma window_time k z a x :
 k=z+a+7 -> firstPrice k x ->
 clockAt (windowRows k z) (visits_left a)<=x.
Proof.
 intros K X. pose proof (early_limit k (z+a) x K X) as E.
 change (visits_left (S (S (S (z+a))))<=x) in E.
 assert (T:forall D b,clockAt D (visits_left b)=visits_left (length D+b)).
 { intros D. induction D as [|v D IH];intro b;[reflexivity|].
   cbn [clockAt length Nat.add]. rewrite IH,last_age. reflexivity. }
 rewrite T,window_length. exact E.
Qed.
Theorem exact_frame k z : k=z+7 -> lastPrices (originD k z) (originR k z) 3 -> FrameGuard k z (windowRows k z).
Proof.
 intros E P. assert (E0:k=z+0+7) by lia. destruct (window_ready k z 0 E0) as [N U].
 split;[apply window_length|]. split;[exact N|].
 destruct (first_price k ltac:(lia)) as (x & X & _).
 split;[|split;[exact (lin3e619_join.paid_prefix _ _ _ (left_enough 0) U)|exact P]].
 exists x. split;[exact X|]. exact (Nat.le_trans _ _ _ (earlier_clock _ _ _ (left_enough 0)) (window_time _ _ _ _ E0 X)).
Qed.
End lin3e763_prices.

Module lin3e763_law.
Import List lin3e570_row lin3e584_row lin3e584_plan lin3e642_pay lin3e630_seed lin3e635_stream lin3e762_edge lin3e763_prices lin3e763_facts
 lin3e644_row lin3e644_drive lin3e646_variable lin3e642_fund lin3e642_fee lin3e642_clock.
Local Opaque altitude profile amount lin3e550_first.firstPrice lin3e565_tail.thirdLength visits_left lin3e583_block.routePaid rowFacts
 lin3e583_four.initialBill lin3e640_stop.lastPrices fourFund rowFund.
Lemma first_service k z a : k=z+a+7 ->
 let d:=profile k (S z) in let r:=amount k (S z) in
 (forall u,u<visits_left a -> rowFund d r u) /\
 (forall u,u+4<=visits_left a -> fourFund d r u).
Proof.
 intro E. destruct z as [|z].
 - split;[exact (fifth_paid k a E)|exact (fun u=>fifth_four k a u E)].
 - pose proof (generated_facts k (S (S z)) a ltac:(lia) ltac:(lia)) as H.
   exact (proj2 (proj2 (pay_one k (S (S z)) a _ _ ltac:(lia) ltac:(lia) H (lin3e646_variable.row_tests k)))).
Qed.
Theorem window_prices k z : k=z+7 -> lin3e640_stop.lastPrices (originD k z) (originR k z) 3.
Proof.
 intro E. destruct (first_service k z 0 ltac:(lia)) as [F G]. pose proof (left_enough 0).
 split;[exact (G 3 ltac:(lia))|]. intros i L. exact (F i ltac:(lia)).
Qed.
End lin3e763_law.

Module lin3v11_word.
Import lin3e707_cost lin3r_rules lin3e476_step lin3e606_gate lin3e606_map lin3e472_entry lin3e472_return lin3e123_tg lin3e206_toll lin3e96_ind
 lin3e107_cfold lin3e91_chain lin3e608_map lin3e111_conv lin3e608_fold lin3e608_transfer lin3e618_gap lin3e741_even lin3e681_map lin3e111_marg
 lin3e714_reserve lin3e714_train lin3e599_paid lin3e740_test lin3e684_advance lin3e721_fund lin3e93_sweep.
Local Opaque BQ lin3e107_sweep.vfrzX vmk vend p4 credit restored LevelInv.
Lemma freeze_budgetG_cap r m q I P b :
 (1<=r<=1073741824)%Z -> 128<=P -> 64<=q -> q<=limit P -> paidEnd m q ->
 lin3xs6_rel.margin r (p4 P) K1 0 q b (K1,[],q,I) ->
 (12*Z.of_nat q+12<=I /\ credit m+3*p4 (q-17)<=I-4*Z.of_nat q-6)%Z.
Proof.
 intros Rr L Q U D A.
 destruct (lin3xs6_rel.bounds r (p4 P) K1 0 q b _ ltac:(lia) (big_price P L) (lin3e707_cost.small_cost P q L U) A)
    as (t & M & B & C).
 cbn [Mg] in M. cbn [zl keep isV] in C. pose proof (BQ_ge q).
 assert (Y:(256*p4 (q-16)<=p4 q)%Z).
 { replace 256%Z with (4^4)%Z by reflexivity.
   rewrite !p4_eq,<-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia. }
 assert (Y2:(65536*p4 (q-16)<=p4 q)%Z).
 { replace 65536%Z with (4^8)%Z by reflexivity.
   rewrite !p4_eq,<-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia. }
 pose proof (big_price P L). unfold paidEnd in D. rewrite (spare q Q) in Y,Y2,D.
 pose proof (p4_pos (q-17)).
 assert (Y3:(p4 q=17179869184*p4 (q-17))%Z).
 { replace 17179869184%Z with (4^17)%Z by reflexivity.
   rewrite !p4_eq,<-Z.pow_add_r by lia. f_equal. lia. }
 assert (Y4:(4*Z.of_nat (q-17)+5<=p4 (q-17))%Z).
 { rewrite p4_eq. replace (q-17) with (3+(q-20)) by lia. generalize (q-20). intro k.
   induction k as [|k IH];[cbn;lia|].
   replace (Z.of_nat (3+S k)) with (Z.succ (Z.of_nat (3+k))) by lia. rewrite Z.pow_succ_r by lia. lia. }
 assert (C2:forall z y:Z,(z<=r*y -> 0<z -> z<=1073741824*y)%Z) by (intros z y Z1 Z2;(clear - Q Rr Z1 Z2;nia)).
 pose proof (p4_pos q).
 first [pose proof (C2 _ _ C ltac:(lia));lia|lia].
Qed.
Lemma freeze_budgetG r m q I P b :
 (1<=r<=r)%Z -> 128<=P -> 64<=q -> q<=limit P -> paidEnd m q ->
 margin r (p4 P) K1 0 q b (K1,[],q,I) ->
 (12*Z.of_nat q+12<=I /\ credit m+3*p4 (q-17)<=I-4*Z.of_nat q-6)%Z.
Proof. intros (R & _) L Q U D F. exact (freeze_budgetG_cap 1073741824 m q I P b ltac:(lia) L Q U D (lin3xs6_rel.marginF_cap r (p4 P) K1 0 q b (K1,[],q,I) R F)). Qed.
Theorem frozen_stepG r m q I W G a P b :
 let src:=counted m (K1,[],q,I) W G a (fun x=>x) in let T:=a+cl K1 [] W+N.to_nat G in
 (1<=r<=r)%Z ->
 3<=m -> 128<=P -> q<=limit P -> paidEnd m q -> funded m true q ->
 margin r (p4 P) K1 0 q b (K1,[],q,I) -> Rep (K1,[],q,I) W G -> c0 -[tm]->+ src ->
 exists dst,src -[tm]->+ dst /\ afterSweep m true q T I dst.
Proof.
 intros src T Rr M L U D [Long Height] A R B.
 pose proof Long as (F & Q & N & _).
 destruct (freeze_budgetG r m q I P b Rr L Q U D A) as (X & Low).
 destruct (freeze_return m q I W G a Q X R) as (pay & E & Run).
 fold T in E.
 destruct (frozen_both m pay q (3*p4 (q-17)) ltac:(pose proof (p4_pos (q-17));lia) ltac:(lia))
    as (gd & Path & Eq & Room).
 pose proof (progress_trans _ _ _ _ Run Path) as Step.
 pose proof (frozen_residue m q (Z.of_nat T+I) pay gd E Eq) as Digit.
 rewrite mark_digit,finite_charge in Digit.
 assert (V:LevelInv m true q gd (outDigit true T I)
   (DthAt (S m) (Fb1R (S m)) false gd (right_at true q))).
 { exact (conj M (conj (progress_trans _ _ _ _ B Step) (conj F (conj Room
      (conj eq_refl (conj N Digit)))))). }
 pose proof (restore_request _ _ _ (fields_full _ _ _ _ _ _ V) Height) as Restore.
 eexists. split;[exact Step|].
 assert (J:Z.of_nat gd=entryGap m true q T I).
 { unfold entryGap,foldChange. lia. }
 assert (K:outGap m true q T I=gd).
 { unfold outGap. rewrite <-J. apply Nat2Z.id. }
 unfold afterSweep. rewrite K. exact (conj J (conj V (conj Long Restore))).
Qed.
End lin3v11_word.

Module lin3zh2_arm.
(* The contact row profile k 0 is ready to be hit at its first three dates, any level 6<=k<60: lin3e689_arm.arm_at_depth at row 0 *)
Import List lin3e9_inv lin3e41_tow lin3e42_fast lin3e579_speed lin3e270_range lin3e267_law lin3e581_range lin3e568_cut lin3e550_first lin3e584_row
 lin3e584_plan lin3e568_lead lin3e585_origin lin3e585_age lin3e570_row lin3e229_hit lin3e581_paid lin3e622_scan lin3e272_residue lin3e581_gate
 lin3e622_first lin3e622_formula lin3e687_link lin3e686_pay lin3e645_wide lin3e592_limit lin3e592_base lin3e597_cut.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e570_ready.childClock profile amount hitY hitValue.
Theorem start0 k : 6<=k -> lin3e579_class.compatible (profile k 0) /\ lin3e516_order.odd_at (digits (rowIndex 0)) (15*lin3e573_order.capital (profile k 0) (amount k 0)) /\ (0<=lin3e573_order.capital (profile k 0) (amount k 0))%Z /\ LvD (profile k 0).
Proof.
 intro K. destruct (first_price k ltac:(lia)) as (x & X & _). destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
 split;[rewrite profile_zero;exact (lin3e579_tower.generated_class k 2 (rowClass 0) (k+11) 0 0 0 ltac:(lia) (lin3e267_landing.bound5 k ltac:(lia)))|].
 split;[pose proof (lin3e599_bill.digits_four k x y _ K X Y (le_n _)) as D;rewrite <-(initial_plan k y 0 0) in D;exact D|].
 split;[exact (proj2 (lin3e598_fund.fourth_band k x y K X Y))|rewrite profile_zero;apply lin3e267_class.fifth_ok;lia].
Qed.
Lemma initial_accept0 k :
 let d:=profile k 0 in let r:=amount k 0 in
 6<=k -> k<60 -> (0<=initialHit d r)%Z -> accepts (dP d) (initialHit d r).
Proof.
 intros d r K W X. destruct (start0 k K) as (_ & V0 & _ & D).
 assert (U:~lock 0 0<=k) by (pose proof (base_room 0 0);lia).
 set (i:=rowIndex 0) in *. set (j:=childH k i) in *.
 destruct (all_width k 0 K ltac:(lia)) as [H J].
 assert (Width:S j<=digits i).
 { pose proof (speed_room 0) as A. unfold lock in U. change (speed (S (rowIndex 0))*1<=k -> False) in U.
   unfold j,childH,span,digits,i. unfold rowIndex in *. lia. }
 assert (M:forall v,(rowPrice d r v mod mZ j=residue k j i)%Z).
 { intros v. apply (paid_residue k i (rowClass 0) (span k i) 0 0 0 r v j ltac:(lia) H D V0).
   exact (Nat.le_trans _ _ _ Width (Nat.le_add_l _ _)). }
 assert (E:(initialHit d r mod mZ j=bill k i mod mZ j)%Z).
 { rewrite first_prices by exact D.
   rewrite <-hit_closed by exact (proj1 (regA_PL k (S (S i)) ltac:(lia))).
   exact (collision_residue k i j _ _ _ ltac:(lia) H J (M 0) (M 1)). }
 assert (Y:(Z.to_N (bill k i mod mZ j)=(Z.to_N (initialHit d r) mod 4^N.of_nat (S j)))%N).
 { rewrite <-E. apply N2Z.inj. rewrite N2Z.inj_mod,N2Z.inj_pow,nat_N_Z.
   rewrite !Z2N.id by (try exact X;apply Z.mod_pos_bound,mZ_pos). reflexivity. }
 exists j,j,0. rewrite <-Y. exact (bill_gate k i ltac:(lia) ltac:(unfold i,rowIndex;lia)).
Qed.
Theorem arm0 k u :
 let d:=profile k 0 in let r:=amount k 0 in let g:=rowIn d r in
 6<=k -> k<60 -> lin3e261_birth.seedRoom d u ->
 lin3e619_short.armed d u (g 0) (g 1) (g 2) (rowPrice d r 2) /\ (4*initialHit d r<=lin3e93_sweep.p4 (2*S (dP d)+2))%Z.
Proof.
 intros d r g K W Seed. destruct (start0 k K) as (_ & _ & Cp & _).
 assert (R:RegA (dP d)) by exact (regA_PL k 4 ltac:(lia)).
 assert (F:forall h,h<3 -> rowFund d r h) by (intros h H;exact (lin3e642_short.pay_first6 k h K W ltac:(lia))).
 pose proof (first_hit d r R Cp F) as Hit.
 split;[|exact (proj2 Hit)].
 destruct (scan_second d r F) as (A & B & Scan & Z0).
 refine (conj R (conj Seed (conj A (conj B (conj Scan (conj Z0 _)))))).
 apply (proj1 (lin3e619_guard.pair_route d _ _ _ R A B)). apply lin3e582_route.accepted_route.
 - rewrite (lin3e619_guard.pair_hit d _ _ _ R A B). exact Hit.
 - rewrite (lin3e619_guard.pair_hit d _ _ _ R A B). exact (initial_accept0 k K W (proj1 Hit)).
Qed.
End lin3zh2_arm.
