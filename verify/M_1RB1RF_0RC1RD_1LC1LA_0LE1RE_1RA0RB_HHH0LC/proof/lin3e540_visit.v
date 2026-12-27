From L3 Require Import d31_to_e16_pi e106_to_e194_cut e17_to_f74_low e184_to_e227_upper e208_to_e371_end e224_to_e483_uniform e227_to_e335_child
 e229_to_e233_mark e229_to_e302_slope e229_to_e549_four e232_to_e493_land e235_to_e538_residue e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes
 e252_to_e391_range e491_to_e706_join e499_to_e512_hit.
From BusyCoq Require TM.
From L3 Require lin3e41_tow lin3e221_loop.
Import lin3e20_zone lin3e41_tow lin3e223_place lin3e279_rows lin3e366_train lin3e221_loop lin3e233_mark lin3e525_relay lin3e526_stop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e476_step lin3e233_train.
Import lin3e529_rows lin3e526_join lin3e529_join lin3e525_tick lin3e476_step lin3e491_instances lin3e233_train lin3e371_end lin3e532_budget
 lin3e299_loose lin3e539_limit lin3e539_unwind lin3e521_scale lin3e540_cross lin3e540_touch.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass lin3e529_amount.stopMass
 lin3e529_amount.stopValue lin3e366_drop.nextD lin3e366_drop.billD lin3e529_send.pricePair bigToken lin3e257_exit.exitR lin3h15_e504_hist.due
 lin3e257_div.token lin3e257_div.bill lin3h16_e507_seq.fee lin3e230_cost.thirdGap lin3h17_e512_turn.refund lin3h16_e512_range.payout lin3e280_gap.coin quote
 lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue lin3e258_forecast.forecast.
Section Far. Context {ic:lin3e476_step.Far}.
Lemma short_grows j p : p<sizeD j (p-2).
Proof. unfold sizeD,lin3e233_train.z3. lia. Qed.
Inductive visit (ka Q:nat) : bool -> nat -> list lev -> bool -> nat -> list lev -> Prop :=
| regularVisit db p z w :
   Rise (upperP ka) (atDate ka Q) z w ->
   visit ka Q db p z db p w
| shortVisit d ds row ss p :
   let r:=atDate ka Q in let a:=d::ds in let b:=row::ss in
   let j:=child_size a in let e:=sizeD j (p-2) in
   dP d=upperP ka -> stops d ds row ss r -> scales3 j (p-2) ->
   visit ka Q true p (zoneT a b []) false e (newRows a b r p)
| contactVisit ds ss C x v p :
   let r:=atDate ka Q in
   descend (upperP ka) ds ss r C x v -> spacing C p ->
   visit ka Q false p (zoneT ds ss [loose C v]) true (dbHeight C p)
      (refill ds ss r (Z.to_nat (reward C p x v))).
Lemma order_visit ka Q a p z b e w : visit ka Q a p z b e w -> p<=e.
Proof.
 intro H. destruct H.
 - exact (le_n _).
 - exact (Nat.lt_le_incl _ _ (short_grows j p)).
 - unfold dbHeight,endHeight. lia.
Qed.
Theorem visit_step n Fb i Q a p z b e w c :
 roomAt n Q -> e+3<=i -> visit (level n) Q a p z b e w ->
 stage n Fb i Q a p z c ->
 exists dst, c -[tm]->+ dst /\ stage n Fb i (S Q) b e w dst.
Proof.
 intros Room Credit V. destruct V as [db p z w A|d ds row ss p r a b j e D Stop Scale|
    ds ss C x v p r Scan Space].
 - intros (R & Tail & F).
   destruct (free_step _ _ _ _ _ _ _ Room F A) as (dst & P & Y).
   exists dst. split;[exact P|]. exists R. exact (conj Tail Y).
 - intros (R & (f & bare & u & Idx & Money & Store) & F).
   pose proof (short_grows j p) as G.
   destruct (spend _ _ _ _ G Credit Money) as [Funds Next].
   destruct (free_stop _ _ _ _ _ _ _ _ _ D Stop F) as (mid & A & H).
   destruct (restore_all n Fb R Q a b p f (right_at bare u) mid Room Scale Store
     (right_finite bare u) Funds H) as (Paid & dst & T & B & Eq & Out).
   exists dst. split;[exact (progress_trans _ _ _ _ A B)|].
   exists T. split;[|exact Out].
   exists (Z.to_nat (Z.of_nat f-snd (quote a b r p))),bare,u.
   exact (conj Idx (conj (credit_back _ _ _ _ _ _ _ G Money Paid) Eq)).
 - exact (contact_step n Fb Q ds ss C x v c p i Room Space Credit Scan).
Qed.
End Far.
