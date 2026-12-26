(* lin3xt3_lcut (written by work/lin3xt3/gen_line.py): A TOWER OF ROWS, EACH ROW (any index, any number of them) PAID at its first date, or UNPAID there and paid at the next: crossed (odd date, lin3xb7_cut) or spent (date 2 mod 4, lin3xf4_cut).  cascadeV / any_bottomL: twins of lin3w09_cut.cascadeL / cascade_bottomL *)
From L3 Require lin3xb7_cut lin3xf4_cut lin3x21_size lin3i36_visit lin3x12_guard.

From L3 Require lin3e594_prefix lin3e729_caller lin3e227_upper lin3e774_inside lin3e774_walk lin3e767_walk lin3e34_tr lin3e27_merge lin3e558_quiet lin3e732_parent lin3e695_edge lin3e323_base lin3i41_prices lin3e9_unit.
From BusyCoq Require TM.
From L3 Require lin3e257_budget lin3e288_reserve lin3e318_three lin3e323_base lin3e552_start lin3e558_quiet lin3e670_full lin3e716_empty lin3i36_visit lin3i38_kept lin3i49_form lin3v09_root lin3v18_second lin3w09_cut lin3w09_lean lin3w18_low lin3w36_row lin3x08_tick.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e39_inst lin3e41_tow lin3e42_fast lin3e551_read lin3e565_seed lin3e570_ready lin3e525_tick lin3e569_track lin3e570_row lin3e664_prefix lin3e664_head lin3e665_align lin3e672_lean lin3e675_zero lin3e659_bound.
Import ListNotations.
From L3 Require Import lin3e716_rear lin3e716_iter lin3e729_slots lin3f27_fold lin3e663_drift lin3e695_drop lin3e695_turn.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation visitsV := lin3i36_visit.visitsV.
Local Notation overV := lin3i36_visit.overV.
Local Notation stackV := lin3i36_visit.stackV.
Local Notation rapid := lin3e318_three.rapid.
From L3 Require Import lin3e9_unit lin3e9_inv.
Local Notation leanRoute := lin3w09_lean.leanRoute.
Local Notation routesTo := lin3w09_cut.routesTo.
Local Notation cutsL := lin3w09_cut.cutsL.
Local Notation crossOf := lin3w36_row.crossOf.
Local Notation layerOK := lin3v18_second.layerOK.
Local Notation residue d := (((dkap d+(dlam d-1)*dc d) mod mZ (dh d)=0)%Z).
Local Notation tollL := lin3e227_upper.tollL.
Local Notation trainPrice := lin3e774_inside.trainPrice.
Local Notation MRof := lin3e34_tr.MRof.
Definition oneRow (P:nat) (g:nat->Z) (d:ldat) (r:Z) (h m mA:nat) (w:rowD) : Prop :=
 cutsL P g [(d,r)] h m mA [w] \/ lin3xb7_cut.cutsX P g [(d,r)] h m mA [w] \/ lin3xf4_cut.cutsU P g [(d,r)] h m mA [w].
Inductive cutsV : nat -> (nat->Z) -> list (ldat*Z) -> nat -> nat -> nat -> list rowD -> Prop :=
| cv_nil P g h mA : h<=mA -> cutsV P g [] h h mA []
| cv_row P g d r l h h1 m mA w ws : oneRow P g d r h1 m mA w -> cutsV (Pnx (dP d)) (childClock d r) l h h1 h1 ws -> cutsV P g ((d,r)::l) h m mA (w::ws).
Lemma one_over A P g d r h m mA w : oneRow P g d r h m mA w -> visitsV P g mA A -> visitsV (Pnx (dP d)) (childClock d r) h (lin3i36_visit.overV A d r).
Proof.
 intros [C|[C|C]] V.
 - inversion C as [|P0 g0 d0 r0 l0 h0 h1 m0 mA0 i q ws0 EP Eg Rg Pay C' Hq Fu Vi L Ra Li Du Hu Hm Fit Fo Mk];subst. inversion C';subst.
   refine (lin3w09_cut.over_visitsL A d r mA _ Rg _ Pay (lin3i36_visit.visits_ext _ _ _ _ _ Eg V));clear - Hu Hm;lia.
 - inversion C as [P0 g0 d0 r0 l0 h0 h1 m0 mA0 i q ws0 EP Eg Rg Pay C' Hq Fu Vi L Ra Li Hr Du Du1 Od Hu Hm Cap Lay Fo Mk];subst. inversion C';subst.
   refine (lin3w09_cut.over_visitsL A d r mA _ Rg _ Pay (lin3i36_visit.visits_ext _ _ _ _ _ Eg V));clear - Hu Hm;lia.
 - inversion C as [P0 g0 d0 r0 l0 h0 h1 m0 mA0 i q ws0 EP Eg Rg Pay C' Hq Fu Vi L Ra Li Hr Du Du1 Od Hu Hm Cap Tl Fi Fo Mk];subst. inversion C';subst.
   refine (lin3w09_cut.over_visitsL A d r mA _ Rg _ Pay (lin3i36_visit.visits_ext _ _ _ _ _ Eg V));clear - Hu Hm;lia.
Qed.
Lemma one_rowK A P g d r h m mA w R t c : oneRow P g d r h m mA w -> visitsV P g mA A -> lin3i36_visit.overV A d r R h t c ->
 exists u fv T post dst,w=(d,r,u,m,fv) /\ u<m /\ c -[tm]->+ dst /\ A T m post dst /\
  kept d r m (wideMarker d r (m-1)) T post (rearAfter d r u (u/2) (m-u) (slotRuns (dP d) fv (runsZ (Pnx (dP d)) t R))) /\
  P=dP d /\ viable d r /\ rapid d /\ linedUp d /\ (forall a,canKeep d r (u+a) (savedCount d r u (u/2) a)).
Proof.
 intros C V O.
 assert (X:exists u fv ws' T post dst,[w]=(d,r,u,m,fv)::ws' /\ u<m /\ c -[tm]->+ dst /\ A T m post dst /\
  kept d r m (wideMarker d r (m-1)) T post
   (rearAfter d r u (u/2) (m-u) (slotRuns (dP d) fv (rowsRuns ws' (runsZ (lin3i38_kept.topP P [(d,r)]) t R)))) /\
  P=dP d /\ viable d r /\ rapid d /\ linedUp d /\ (forall a,canKeep d r (u+a) (savedCount d r u (u/2) a))).
 { destruct C as [C|[C|C]].
   - exact (lin3w09_cut.cascade_bottomL d r [] P g h m mA [w] A R t c C V O).
   - exact (lin3xb7_cut.cross_bottomL d r [] P g h m mA [w] A R t c C V O).
   - exact (lin3xf4_cut.spent_bottomL d r [] P g h m mA [w] A R t c C V O). }
 destruct X as (u & fv & ws' & T & post & dst & E & X). injection E as -> <-. exists u,fv,T,post,dst. split;[reflexivity|exact X].
Qed.
Theorem cascadeV l : forall P g h m mA ws A R t c,
 cutsV P g l h m mA ws -> visitsV P g mA A -> stackV A l R h t c ->
 exists T post dst,c -[tm]->* dst /\ A T m post dst /\
  runsZ P post T=rowsRuns ws (runsZ (lin3i38_kept.topP P l) t R).
Proof.
 induction l as [|[d r] l IH];intros P g h m mA ws A R t c C V S0.
 - inversion C;subst. cbn [lin3i36_visit.stackV] in S0. exists R,t,c. split;[constructor|]. split;[exact S0|reflexivity].
 - inversion C as [|P0 g0 d0 r0 l0 h0 h1 m0 mA0 w ws0 One C'];subst. cbn [lin3i36_visit.stackV] in S0.
   destruct (IH _ _ _ _ _ _ _ _ _ _ C' (one_over _ _ _ _ _ _ _ _ _ One V) S0) as (T1 & post1 & c1 & Run1 & O1 & W1).
   destruct (one_rowK _ _ _ _ _ _ _ _ _ _ _ _ One V O1) as (u & fv & T & post & dst & -> & Hu & Run2 & End & Kp & EP & _).
   exists T,post,dst. split;[exact (evstep_trans _ _ _ _ Run1 (progress_evstep _ _ _ Run2))|]. split;[exact End|].
   cbn [rowsRuns lin3i38_kept.topP]. rewrite <-W1. subst P.
   apply (lin3i38_kept.kept_word d r u m _ T post _ _ (Nat.lt_le_incl _ _ Hu) Kp).
   destruct (m-u) as [|j] eqn:Ej;[exfalso;lia|]. cbn [savedCount]. f_equal. lia.
Qed.
Theorem any_bottomL d r l P g h m mA ws A R t c :
 cutsV P g ((d,r)::l) h m mA ws -> visitsV P g mA A -> stackV A ((d,r)::l) R h t c ->
 exists u fv ws' T post dst,ws=(d,r,u,m,fv)::ws' /\ u<m /\ c -[tm]->+ dst /\ A T m post dst /\
  kept d r m (wideMarker d r (m-1)) T post
   (rearAfter d r u (u/2) (m-u) (slotRuns (dP d) fv (rowsRuns ws' (runsZ (lin3i38_kept.topP P ((d,r)::l)) t R)))) /\
  P=dP d /\ viable d r /\ rapid d /\ linedUp d /\ (forall a,canKeep d r (u+a) (savedCount d r u (u/2) a)).
Proof.
 intros C V S0. inversion C as [|P0 g0 d0 r0 l0 h0 h1 m0 mA0 w ws0 One C'];subst. cbn [lin3i36_visit.stackV] in S0.
 destruct (cascadeV _ _ _ _ _ _ _ _ _ _ _ C' (one_over _ _ _ _ _ _ _ _ _ One V) S0) as (T1 & post1 & c1 & Run1 & O1 & W1).
 destruct (one_rowK _ _ _ _ _ _ _ _ _ _ _ _ One V O1) as (u & fv & T & post & dst & -> & Hu & Run2 & End & Kp & X).
 exists u,fv,ws0,T,post,dst. split;[reflexivity|]. split;[exact Hu|]. split;[exact (evstep_progress_trans _ _ _ _ Run1 Run2)|]. split;[exact End|].
 split;[cbn [lin3i38_kept.topP];rewrite <-W1;exact Kp|exact X].
Qed.
Lemma any_ten P g y l h m mA ws : cutsV P g (y::l) h m mA ws -> 10<=m.
Proof.
 intro C. inversion C as [|P0 g0 d0 r0 l0 h0 h1 m0 mA0 w ws0 One C'];subst.
 destruct One as [X|[X|X]];[exact (lin3x21_size.cut_ten _ _ _ _ _ _ _ _ X)|exact (lin3xb7_cut.cross_ten _ _ _ _ _ _ _ _ X)|exact (lin3xf4_cut.spent_ten _ _ _ _ _ _ _ _ X)].
Qed.
(* THE WORD A ROW HOLDS: e = unpaid at its first date x = thirdDate h + q; then the row starts at S x with the lowered word *)
Definition dueOf (d:ldat) (r:Z) (x:nat) : lin3e257_budget.fields := if x mod 2 =? 1 then lin3w36_row.crossOf d r x else lin3xf4_cut.spentOf d r x.
Definition dueFront (q:nat) : lin3f27_link.front := match q with 0 => lin3f27_link.FV | _ => lin3f27_link.F1 end.
Definition dateOf (e:bool) (u:nat) : nat := if e then S u else u.
Definition wordOf (e:bool) (d:ldat) (r:Z) (h q:nat) : lin3e257_budget.fields := if e then dueOf d r (lin3e565_seed.thirdDate h+q) else lin3i38_kept.cutFields d r h q.
Definition frontOf (e:bool) (q:nat) : lin3f27_link.front := if e then dueFront q else lin3x12_guard.cutFront q.
Lemma due_even d r h q : q=1 -> dueOf d r (lin3e565_seed.thirdDate h+q)=lin3xf4_cut.spentOf d r (lin3e565_seed.thirdDate h+q).
Proof. intros ->. unfold dueOf,lin3e565_seed.thirdDate. replace (9+4*h+1) with (0+(5+2*h)*2) by lia. rewrite Nat.Div0.mod_add. reflexivity. Qed.
Lemma due_odd d r h q : q=0 \/ q=2 -> dueOf d r (lin3e565_seed.thirdDate h+q)=lin3w36_row.crossOf d r (lin3e565_seed.thirdDate h+q).
Proof.
 unfold dueOf,lin3e565_seed.thirdDate. intros [->| ->];[replace (9+4*h+0) with (1+(4+2*h)*2) by lia|replace (9+4*h+2) with (1+(5+2*h)*2) by lia];rewrite Nat.Div0.mod_add;reflexivity.
Qed.
