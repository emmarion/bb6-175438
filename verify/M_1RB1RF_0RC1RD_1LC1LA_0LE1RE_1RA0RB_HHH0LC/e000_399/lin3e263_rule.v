From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_free lin3e41_tow lin3e38_up lin3e34_tr lin3e255_clock lin3e257_gate lin3e257_budget lin3e257_full lin3e257_forget lin3e258_forecast lin3e259_index lin3e261_birth lin3e261_pay.
Import ListNotations.
From L3 Require Import lin3e263_age lin3e263_scheme.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition fullAt Q := Nat.eqb (clockAt Q) 3.
Fixpoint extra (ds:list ldat) (e:ldat) mode Q {struct ds} :=
 match ds with
 | []=>[e]
 | _::tail=>if fullAt Q then extra tail e (older mode) (upperTime mode Q) else []
 end.
Fixpoint topAfter ds e mode Q r top {struct ds} :=
 match ds with
 | []=>brief (seedRow e r)
 | d::tail=>
   let v:=valueAt d tail mode Q r top in
   if fullAt Q then topAfter tail e (older mode) (upperTime mode Q) (forecast d r v) top
   else match tail with []=>localNext d r v | _::_=>top end
 end.
Lemma extra_cases ds e mode Q : extra ds e mode Q=[] \/ extra ds e mode Q=[e].
Proof.
 revert mode Q. induction ds as [|d ds IH];intros mode Q;[right;reflexivity|].
 cbn [extra]. destruct (fullAt Q);[apply IH|left;reflexivity].
Qed.
Lemma dated_step d mode Q r v :
 dated mode Q v -> dated mode (Q+1) (localNext d r v).
Proof.
 intros (A & P & M). change (dated mode (Q+1) (snd (atR d 1 (r,v)))).
 unfold dated. rewrite markers_at,phase_at,P,M,clock_add,marker_step by exact A.
 split;[destruct mode;[exact I|cbn;lia]|split;reflexivity].
Qed.
Lemma free_step d mode Q s r :
 LvD d -> InvLd d s -> Firstd d r (rsOf s) ->
 dated mode Q (brief s) -> fullAt Q=false -> localOK d r (brief s) ->
 hasSpace s /\ roomR d r (length (rsOf s)) /\
 dated mode (Q+1) (brief (slot d r s)) /\
 upperTime mode (Q+1)=upperTime mode Q.
Proof.
 intros D H F A C U. unfold fullAt in C. apply Nat.eqb_neq in C.
 pose proof (proj1 (proj2 A)) as P. rewrite brief_phase in P.
 assert (B:hasSpace s) by (destruct s as [[[xs G] [g|]] [gf|]];try exact I;exact (C (eq_sym P))).
 split;[exact B|]. split.
 - apply (proj2 (scalar_room d s r D H F)).
   destruct s as [[[xs G] [g|]] [gf|]];exact (proj1 U).
 - rewrite (slot_next d s r D H F B). split;[exact (dated_step d mode Q r _ A)|].
   apply next_free. pose proof (digit_lt s). lia.
Qed.
Lemma dated_reset d mode Q r rs G g gf :
 let s:lst:=(rs,G,Some g,Some gf) in let v:=brief s in
 dated mode Q v ->
 dated mode (Q+1) (brief (retained d r rs v)).
Proof.
 intros s v A. pose proof (dated_step d mode Q r _ A) as N.
 pose proof (reset_fields d r rs G g gf _ (eq_refl (outR d r (length rs)))) as V.
 fold s v in V. rewrite <-V in N. exact N.
Qed.
