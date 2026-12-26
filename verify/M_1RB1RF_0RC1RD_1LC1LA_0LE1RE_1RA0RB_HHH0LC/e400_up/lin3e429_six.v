From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e245_window lin3e257_budget lin3e257_forget lin3e257_jump lin3e258_forecast lin3e261_birth lin3e267_class lin3e267_law lin3e272_lift lin3e279_rows lin3e281_clear lin3e292_room lin3e368_opening lin3e372_entry lin3e374_dates lin3e386_fund lin3e388_link lin3e390_depth lin3e390_edge lin3e391_column lin3e391_narrow lin3e391_top lin3e394_scale lin3e401_scale lin3e409_rows lin3e419_tune lin3e41_tow lin3e420_clock lin3e420_room lin3e421_budget lin3e423_amount lin3e426_rows lin3e427_room lin3e427_wide lin3e428_rows lin3e429_block lin3e429_limit lin3e429_offer lin3e42_fast lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e221_loop lin3e368_opening lin3e386_fund.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e257_jump lin3e258_forecast lin3e390_depth lin3e245_window lin3e372_entry lin3e388_link lin3e390_edge lin3e267_law lin3e272_lift lin3e394_scale lin3e401_scale lin3e279_rows lin3e409_rows lin3e374_dates lin3e281_clear lin3e257_forget lin3e391_top lin3e20_zone lin3e391_column lin3e261_birth lin3e267_class lin3e419_tune lin3e420_clock lin3e420_room lin3e421_budget lin3e423_amount lin3e426_rows lin3e427_room lin3e427_wide lin3e428_rows lin3e429_limit lin3e429_offer lin3e429_block lin3e292_room lin3e391_narrow.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition missing_reserve d (z:Z*fields) :=
 let Q:=Pnx (dP d) in let u:=forecast d (fst z) (snd z) in
 narrow d (fst z) (snd z) /\ loose_offer Q u /\
 forall e, dP e=Q -> (0<=dM e)%Z -> ~seedRoom e u /\ ~InvLd e (seedRow e u).
Lemma uncovered d r prev v ds h R :
 let P:=dP d in let Q:=Pnx P in let top:=empty_top prev v in
 LvD d -> RegA P -> RegA Q -> child_size ds=S Q ->
 separation (S Q) (h-2) -> capped_bare ds h v R ->
 top_budget d r top 4 ->
 missing_reserve d (jumpR d r top 3).
Proof.
 intros P Q top L A B E Sep ((_ & _ & Min) & Max) Pay.
 unfold top in *. rewrite empty_amount in Pay |- *.
 unfold bare_size in Min,Max. rewrite E in Min,Max.
 destruct (cleared_offer d r (markers prev) (N.to_nat v) (h-2) L A B Sep
   ltac:(fold P Q;lia) ltac:(fold P Q;lia) Pay) as [H U].
 split;[exact H|]. split;[exact U|].
 intros e F M. apply no_seed;[rewrite F;exact B|exact M|rewrite F;exact U].
Qed.
Definition loose_request n p w chunks idx wait :=
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 let ds:=descriptors 3 D in let h:=height (threeD ka 3) (returnSize n) p in
 chunks=2*pairsB irr 24 591 /\ idx=indexB irr 24 591 /\ wait=waitB irr 24 591 /\
 first_request ds (D 4) fourMode 336 255 /\
 exists l R v u src dst,
 let prev:=outputB 3 D ka irr fourMode 24 144 (brief (seedRow (D 3) u)) 191 in
 let top:=empty_top prev v in let out:=outputB 3 D ka irr fourMode 24 336 top 255 in
 offer_band h u /\ capped_bare ds h v R /\
 DatedBoth n irr l R ds 24 fourMode 336 top src /\ c0 -[tm]->+ src /\
 let r:=remB ka irr 24 591 in
 column_fits 3 D fourMode 591 r /\ past_short (D 3) (bare_size ds h-2) out /\
 missing_reserve (D 3) (column_input 3 D fourMode 591 r,out) /\
 c0 -[tm]->+ dst /\ at_request n irr l R ds 24 fourMode 591 out dst.
Local Opaque lin3e283_scheme.scheduled lin3e283_scheme.rows_at outputB at_request column_input TInv lin3e227_relay.balanceAt jumpR past_short.
Theorem assess_loose n p w chunks idx wait :
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 2<=n -> initialTests n -> lifts3 ka 3 ->
 frozenLifts (contactWidth ka) (ka+9) w (target ka 1) ->
 irr=false -> far_scale (acrossSize n) p -> capped_request n p w chunks idx wait ->
 loose_request n p w chunks idx wait.
Proof.
 intros ka irr D N Test M Gate Br Scale (C & I & V & First & l & R & v & u & src & dst &
     Offer & Train & Start & Path & Run & At).
 assert (K:3<=ka) by (unfold ka,level;lia).
 set (ds:=descriptors 3 D).
 set (h:=height (threeD ka 3) (returnSize n) p).
 destruct bare_clock as (Clock & _ & Cover).
 assert (L:LvD (D 3)) by exact (fifth_ok ka (ka+11) (ka+12) 3 K).
 destruct (visit_budget 3 3 n irr l R 3 (ka+7) (ka+8) 3 (ka+9) (ka+10) w
   24 fourMode 336 src 95 255 12200%Z _ ltac:(lia)
   (four_ready ka w K) (four_uniform ka w K (proj2 Test) M Gate) Clock
   (call591 (D 0) (D 1) (D 2) (D 3) (D 4)) Cover ltac:(lia)
   (bare_window n N Test) eq_refl eq_refl L Start) as (Fit & Pay & Eq).
 destruct (far_bare ds h v R (dP (D 3)) eq_refl (proj1 Train)) as [Size Min].
 pose proof (cleared_wide (D 3) _ _ v _ L (regA_PL ka 4 K) Size Min Pay) as Wide.
 pose proof (eq_ind_r (past_short (D 3) (bare_size ds h-2)) Wide (f_equal (@snd Z fields) Eq)) as Bound.
 pose proof (uncovered (D 3) _ _ v ds h R L (regA_PL ka 4 K) (regA_PL ka 5 K)
   eq_refl (bare_separation n p w Br Scale) Train Pay) as U.
 pose proof (eq_ind_r (missing_reserve (D 3)) U Eq) as Gap.
 split;[exact C|]. split;[exact I|]. split;[exact V|]. split;[exact First|].
 exists l,R,v,u,src,dst. exact (conj Offer (conj Train (conj Start (conj Path
   (conj Fit (conj Bound (conj Gap (conj Run At)))))))).
Qed.
Local Opaque capped_request.
