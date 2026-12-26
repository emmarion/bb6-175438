From L3 Require lin3e257_budget lin3e257_counts lin3e257_free lin3e258_scale lin3e259_index lin3e263_scheme lin3e283_age lin3e283_scheme lin3e285_index lin3e287_feed lin3e287_orbit lin3e289_split lin3e336_rows lin3e345_join lin3e38_up lin3e41_tow lin3e42_fast lin3e467_orbit.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e257_counts lin3e257_free lin3e263_scheme lin3e259_index lin3e258_scale lin3e283_age.
From Coq Require Import String.
From L3 Require Import lin3e336_rows lin3e42_fast lin3e345_join lin3e287_feed lin3e287_orbit lin3e289_split lin3e285_index lin3e467_orbit lin3e283_scheme.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e257_jump.affineAt lin3e257_forget.atR betweenD lin3e259_origin.incoming lin3e259_origin.recover lin3e259_trail.rebuildOne HighB lower_cost payable_at.
Theorem second_band d e f ds h s t y ts r z Q q j F top final low st rest :
 let stack:=d::e::f::ds in
 TowD stack -> fixedClass d -> TInv stack (s::t::y::ts) -> Firstd d r (rsOf s) ->
 scheduled stack (s::t::y::ts) z Q top -> ready_date z Q -> ready_date (over z) (age z Q) ->
 affine_feed (S q) d r F -> payable_at q stack h z Q F top ->
 RegA (dP e) -> residues e -> q/4=4*j+6 -> age z (Q+q)=age z Q+q/4 ->
 List.length low=1 -> rows_at stack z (Q+q) (F q) final=(low++st::rest)%list ->
 HighB (dP e) (brief st).
Proof.
 intros stack D K T R [A [B _]] C C1 M P Reg Res N Age L Eq.
 assert (X:clockAt (age z Q)=0) by exact (proj1 C1).
 destruct D as (D & J & E & I0 & V).
 destruct (link_exists _ _ _ _ _ _ J T) as (u & Link).
 pose proof (proj2 (proj2 T)) as U.
 destruct (link_exists _ _ _ _ _ _ I0 U) as (v & Up).
 pose proof (initial_first _ _ _ _ _ J Link) as R1.
 pose proof (proj2 (proj2 (proj2 J))) as K1.
 destruct (proj1 (split_any q d e _ h z Q F top C) P) as [Price Next].
 destruct (proj1 (split_any (q/4) e f ds h (over z) (age z Q) (pass_up d z Q F) top
   C1) Next) as [Price1 _].
 assert (P0:row_paid d r (brief s) q).
 { apply (proj1 (cost_equiv _ _ _ _ _ z Q q F D E K J (proj1 T) R (proj1 Link) A (proj1 C)
     (fun i H=>M i ltac:(lia)))). exact Price. }
 assert (M1:affine_feed (q/4) e u (pass_up d z Q F)).
 { pose proof (Nat.div_mod q 4 ltac:(lia)).
   exact (upper_feed _ _ _ _ _ z Q (q/4) F D E K J (proj1 T) R (proj1 Link) A (proj1 C)
     (fun i H=>M i ltac:(lia)) (fun i H=>P0 i ltac:(lia))). }
 pose proof (proj1 (cost_equiv _ _ _ _ _ (over z) _ _ _ E (proj1 V) K1 I0
   (proj1 U) R1 (proj1 Up) B X M1) Price1) as P1.
 pose proof (proj1 (orbit_end _ _ _ _ _ _ _ _ _ D E K J (proj1 T) R (proj1 Link) A
   (proj1 C) P0 (M q (le_n _)))) as Sent.
 pose proof (proj2 (orbit_end _ _ _ _ _ _ _ _ _ E (proj1 V) K1 I0 (proj1 U) R1 (proj1 Up)
   B X P1 Sent)) as Land.
 destruct low as [|a [|b low]];try discriminate L.
 unfold stack in Eq. cbn [rows_at valueAt app] in Eq. rewrite Age in Eq.
 injection Eq as _ Eq _.
 rewrite <- Eq.
 pose proof (orbit_high _ _ _ _ _ _ _ _ j E (proj1 V) K1 I0 (proj1 U) R1 (proj1 Up)
   B X P1 Reg Res N) as Band.
 rewrite <-Land in Band. exact Band.
Qed.
