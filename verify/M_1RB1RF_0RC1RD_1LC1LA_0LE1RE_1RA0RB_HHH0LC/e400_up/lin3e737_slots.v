From L3 Require lin3e136_foldv lin3e20_zone lin3e41_tow lin3e42_fast lin3e525_tick lin3e557_fields lin3e570_quiet lin3e570_row lin3e570_slots lin3e727_six lin3e729_quiet lin3e734_pair lin3e734_prices lin3e734_slots lin3e737_pair lin3e737_ramp lin3e737_size.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e42_fast.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e136_foldv lin3e727_six.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
From L3 Require Import lin3e41_tow lin3e525_tick lin3e570_row lin3e570_quiet lin3e570_slots lin3e729_quiet lin3e734_pair lin3e136_foldv.
Local Open Scope nat_scope.
Local Opaque lin3e257_div.token rowPrice lin3e271_full.train_cost lin3e93_sweep.p4.
From L3 Require Import lin3e734_prices lin3e557_fields lin3e734_slots lin3e737_size lin3e737_pair lin3e737_ramp.
Local Open Scope nat_scope.
Local Transparent rowPrice.
Lemma odd_offsets u :
 u mod 2=1 ->
 S (u/2)=S u/2 /\ S (u/2)=S (S u)/2 /\ S (S (u/2))=S (S (S u))/2.
Proof.
 intro E. pose proof (Nat.div_mod u 4 ltac:(lia)).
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
Lemma odd_quiet d r h :
 h mod 2=1 ->
 advanceFields d r (h+4) 3 ((h+4)/2,keptAt d r h,None,None)=
 ((h+4+3)/2,sixGap (dP d),Some (feeAt d r (h+4)),
   Some (savedAt d r (h+4) (keptAt d r h))).
Proof.
 intro D. apply odd_slots. rewrite Nat.add_mod by lia. rewrite D. reflexivity.
Qed.
Theorem staged_return d r h b q s :
 let P:=dP d in
 h mod 2=1 -> RegA P -> P mod 4=0 -> paidWindow d r h ->
 stagedRoom b P q -> funding b false P q 3 s ->
 exists a, funding (b+1+1) true (Pnx P) (overSlots P q) 3 a /\
 forall xs,vsweepV s (fieldItems d
   (advanceFields d r (h+4) 3 ((h+4)/2,keptAt d r h,None,None)) xs)=vsweepV a xs.
Proof.
 intros P D R M Pay Room H. rewrite odd_quiet by exact D.
 destruct (from_previous d r h R M Pay) as (A & B & E).
 refine (staged_slots _ _ _ _ _ _ Room (proj1 (proj2 R)) _ B E H).
 split;[split;[exact (proj1 (proj1 A))|]|exact (proj2 A)].
 exact (small_charge P _ _ R M (Pay (S (h+4)) ltac:(lia)) (Pay (S (S (h+4))) ltac:(lia))).
Qed.
