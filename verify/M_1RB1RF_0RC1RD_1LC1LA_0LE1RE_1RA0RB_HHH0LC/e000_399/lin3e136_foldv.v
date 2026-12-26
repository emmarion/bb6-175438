From BusyCoq Require BB62 Helper.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3e93_sweep.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e107_cfold lin3e52_even lin3e131_foldw lin3e133_vlife lin3e133_foldv.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Inductive vitem := VW (it : witem) | VV (p : nat) (g : N).
Definition itemV (it : vitem) (r : side) : side :=
  match it with VW i => itemW i r | VV p g => lin3e52_even.fzV (S p) ([S0]^^(NV p + N.to_nat g) *> r) end.
Fixpoint itemsV (its : list vitem) (r : side) : side := match its with [] => r | it :: t => itemV it (itemsV t r) end.
Definition ilenV1 (it : vitem) : nat := match it with VW i => ilenW1 i | VV p g => 8 * Lp p + 4 * p + 14 + N.to_nat g end.
Fixpoint ilenV (its : list vitem) : nat := match its with [] => 0 | it :: t => ilenV1 it + ilenV t end.
Definition vitemV (s : sst) (it : vitem) : option sst :=
  match it with VW i => vitemW s i | VV p g => if 1 <=? p then vwordV p s g else None end.
Fixpoint vsweepV (s : sst) (its : list vitem) : option sst :=
  match its with [] => Some s | it :: t => match vitemV s it with Some s1 => vsweepV s1 t | None => None end end.
Lemma vitemVC_ok s it s' : vitemV s it = Some s' -> StepOKC s (itemV it) (ilenV1 it) s'.
Proof.
  destruct it as [i|p g]; cbn [vitemV itemV ilenV1]; intro H.
  - assert (H1 : vsweepW s [i] = Some s') by (cbn [vsweepW]; rewrite H; reflexivity).
    pose proof (sweep_lawCW [i] s s' H1) as L. cbn [itemsW ilenW] in L.
    intros W G HR l n r. destruct (L W G HR l n r) as (W' & G' & n' & A & B & C). exists W', G', n'. split; [exact A|]. split; [exact B|lia].
  - destruct (1 <=? p) eqn:E; [|discriminate]. apply Nat.leb_le in E. exact (vwordV_fzV p s g s' E H).
Qed.
Theorem sweep_lawCV its : forall s s', vsweepV s its = Some s' -> StepOKC s (itemsV its) (ilenV its) s'.
Proof.
  induction its as [|it t IH]; intros s s' H; cbn [vsweepV] in H.
  - apply Some_inj in H. subst s'. intros W G HR l n r. exists W, G, n. split; [exact HR|]. split; [apply evstep_refl|cbn [ilenV]; lia].
  - destruct (vitemV s it) as [s1|] eqn:E; [|discriminate]. cbn [itemsV ilenV].
    exact (StepOKC_trans s _ _ s1 _ _ s' (vitemVC_ok s it s1 E) (IH s1 s' H)).
Qed.
Theorem vsweepV_W its : forall s s', vsweepW s its = Some s' -> vsweepV s (map VW its) = Some s'.
Proof.
  induction its as [|it t IH]; intros s s' H; cbn [vsweepW map vsweepV vitemV] in *; [exact H|].
  destruct (vitemW s it) as [s1|]; [exact (IH s1 s' H)|discriminate].
Qed.
Lemma ilenV_W its : ilenV (map VW its) = ilenW its.
Proof. induction its as [|it t IH]; cbn [map ilenV ilenW ilenV1]; [reflexivity|rewrite IH; reflexivity]. Qed.
