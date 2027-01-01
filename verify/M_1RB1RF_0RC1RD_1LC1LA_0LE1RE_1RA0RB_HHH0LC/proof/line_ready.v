(* A line reaches the tenth visit of its contact row. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require contact_height level_number line_descent line_gap machine_rules register_state root_row row_tenth size_costs size_level suffix_short.
From L3 Require Import child_enter line_opening stack_tower.
Import machine_rules level_number root_row.
Local Open Scope nat_scope.
Local Notation exitSize := child_enter.exitSize.
(* The start of a line with n rows above the root. Behind the gap which its
   death uses up stand a frozen register, the gap G, and the short suffix
   that the child left. The child ended at height v+1. *)
Definition resOf n : nat := farE (level n) (exitSize n) n+3.
Definition lineStart n (dst:Q*tape) :=
 exists G k v,line_gap.DeathGap n G (suffix_short.lineTail k v) dst /\ line_descent.ample (resOf n) G /\
  (Z.of_nat G<=register_size.p4 (v+12))%Z /\ contact_height.endWin n v.
(* The same descent as at a regular opening, from the start of a line to
   the last turn of its root. It covers the first line, n=1. *)
Theorem line_ready n src : lineStart n src ->
 exists dst,src -[tm]->+ dst /\ stack_tower.atLast true n (contact_height.tailWidth n) dst.
Proof.
 intros (G & kd & v & At & Am & HG & Win). pose proof (contact_height.window true n v Win) as All. cbv beta iota zeta in All. destruct All as (Size & (Le & Big & _) & V & Wide & Fits).
 set (k:=level n) in *. set (e:=exitSize n) in *. set (f:=farX k e n) in *.
 destruct (row_tenth.row_sizes k e n ltac:(clear - Size;lia)) as (Scale & _).
 refine (stack_tower.to_last true n e (v+f) (resOf n) G _ (contact_height.tailWidth n) src Size ltac:(fold k;lia) (le_n _) _
   ltac:(intros x X;apply (Fits x);cbv zeta in X;fold k in X;lia)
   (line_opening.first_register n (resOf n) G _ src (proj1 (Nat.add_le_mono_r _ _ 3) Le) Am At)).
 assert (CapB:(Z.of_nat G<=register_size.p4 (f-3))%Z) by exact (Z.le_trans _ _ _ HG (register_size.compare_p4 (v+12) (f-3) ltac:(lia))).
 fold k. intros g I B l x (Low & Top) Mid Sum Hold.
 exact (suffix_short.line_leaf kd _ _ _ _ g v l x Scale ltac:(lia) ltac:(change (v+5<=f<=2*v);lia) (conj Low (Z.le_trans _ _ _ Top CapB)) Mid Sum Hold).
Qed.
