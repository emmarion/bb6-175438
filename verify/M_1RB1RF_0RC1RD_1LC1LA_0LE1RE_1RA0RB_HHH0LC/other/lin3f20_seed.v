From L3 Require lin3e123_tg lin3e223_place lin3e227_upper lin3e257_measured lin3e259_index lin3e38_lvl lin3e38_sz lin3e41_tow lin3e504_hist lin3e51_sweepv lin3e573_order lin3e653_find lin3e664_prefix lin3e669_align lin3e669_origin lin3e671_law lin3e695_law lin3e696_last lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e715_saved lin3e717_cap lin3e717_digits lin3e717_gap lin3e717_paid lin3e93_sweep lin3e9_unit lin3f17_row.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e38_sz lin3e38_lvl lin3e41_tow lin3e51_sweepv lin3e123_tg lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist lin3e573_order lin3e664_prefix lin3e669_origin lin3e671_law lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e715_saved lin3e717_paid lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e259_index lin3e695_law lin3e669_align lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque rootDate valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e717_cap lin3e717_gap lin3e717_paid lin3e715_saved lin3e696_last lin3e669_align lin3e653_find lin3e695_law lin3e671_law lin3e717_digits lin3f17_row lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque rootDate valueAt lin3e659_bound.wideMarker.
Lemma unit_alone mg P f s a gs g y :
 (1<=mg)%Z -> 128<=P -> 64<=y -> y<=limit P -> endBounds P y g ->
 vtrain s gs=Some a -> rowAt mg P f y 2 a ->
 exists u,vobj s (OA gs g)=Some u /\
  margin mg (p4 P) (if f then KE else KV) 0 (3+y) 3 u.
Proof.
 intros R L Q U0 ([A B] & Rs) E H. unfold rowAt in *.
 destruct f;cbn [rowK rowH] in *.
 - destruct (bank_end mg (p4 P) K1 1 y a g KE 0 (3+y) R (small_cost P y L U0)
     (big_price _ L) Q ltac:(discriminate) H A B eq_refl) as (u & F & V).
   rewrite Rs in V. exists u. cbn [vobj]. rewrite E. exact (conj F V).
 - destruct (bank_end mg (p4 P) KE 0 y a g KV 0 (3+y) R (small_cost P y L U0)
     (big_price _ L) Q ltac:(discriminate) H A B eq_refl) as (u & F & V).
   rewrite Rs in V. exists u. cbn [vobj]. rewrite E. exact (conj F V).
Qed.
Lemma full_end k y :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let j:=markerAt 2 C in
 let P:=upperP k in let x:=valueAt d r C j in
 7<=k -> ~rootFirst k C -> rootFull k C -> y<=limit P ->
 endBounds P y (Z.to_N (x-tollL P)).
Proof.
 intros C d r j P x K NF Y U.
 destruct (full_last k C K Y) as [X|[_ E]];[contradiction|]. fold j in E.
 unfold rootFull in Y. fold C d r j x P in Y. change (tollL P<=x)%Z in Y.
 pose proof (proj1 (bottom_ready k K)) as V. change (viable d r) in V.
 pose proof (proj1 (room_digits k C ((C+1)/2) K (le_n _) (le_n _))) as Age.
 unfold clearanceExp in Age.
 assert (Ej:j=(C+1)/2) by (unfold j,markerAt;lia).
 assert (J1:1<=(C+1)/2) by (apply Nat.div_le_lower_bound;lia).
 pose proof (root_clearance k C j y K (le_n _) ltac:(lia) U) as D.
 fold C d r x P in D. pose proof (BQ_ge y).
 apply end_form.
 - destruct (boundary_spec (fun i=>(valueAt d r C i<=?AP (dP d))%Z) j) as (_ & _ & S3).
   change (boundary_at (fun i=>(valueAt d r C i<=?AP (dP d))%Z) j) with (rootLen k C) in S3.
   rewrite E in S3. pose proof (proj1 (Z.leb_le _ _) (S3 (j-1) ltac:(lia))) as Bd.
   pose proof (floor_root k (C-1) (j-1) K ltac:(lia)) as Fl. fold d r in Fl.
   pose proof (mark_across d r C (j-1) (proj1 V) ltac:(lia)) as Ma.
   replace (S (j-1)) with j in Ma by lia. fold x in Ma.
   change (valueAt d r C (j-1)<=AP P)%Z in Bd.
   pose proof (regPL k 1 ltac:(lia)) as L. change (RegSz P) in L.
   rewrite (AP_R _ L) in Bd. pose proof (L_A P L). unfold tollL.
   rewrite (UK_R P L),p4_eq. split;[unfold tollL in D,Y;rewrite (UK_R P L) in D,Y;lia|lia].
 - pose proof (marker_digit k C j K ltac:(lia)) as Dg. fold d r x in Dg.
   pose proof (toll_digit k K) as F. fold P in F. lia.
Qed.
