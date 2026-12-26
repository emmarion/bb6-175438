From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require Import lin3e227_relay lin3e223_place lin3e221_loop lin3e226_space lin3e230_fire lin3e233_mark lin3e201_apply lin3e506_start lin3e526_stop lin3e41_tow lin3e20_zone lin3e35_kap lin3e257_budget lin3e219_path lin3e197_dash lin3e224_cross lin3e226_train lin3e225_path lin3h13_zone lin3h15_e505_step lin3h15_e525_plan.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque balanceAt.
Definition openRow ka y : fields :=
 @advance true ka 2 (@advance true ka 1 (@advance true ka 0 (initialFields y))).
Lemma open_calls ka y :
 @calls true ka 0 3 (initialFields y) [] (openRow ka y) [].
Proof.
 exists (@nil lev). split;[reflexivity|]. exists (@nil lev). split;[reflexivity|].
 exists (@nil lev). split;[reflexivity|]. split;reflexivity.
Qed.
Lemma tests_snoc P fn k : forall u a s g z b e h w b' e' h' w',
 testActionsD P fn u k a s g z b e h w -> testAtD P (fn (u+k)) b e h w b' e' h' w' ->
 testActionsD P fn u (S k) a s g z b' e' h' w'.
Proof.
 induction k as [|k IH];intros u a s g z b e h w b' e' h' w' T A.
 - destruct T as (-> & -> & -> & ->). rewrite Nat.add_0_r in A.
   exists b',e',h',w'. split;[exact A|repeat split].
 - destruct T as (a1 & s1 & g1 & z1 & T1 & T). exists a1,s1,g1,z1. split;[exact T1|].
   apply (IH (S u) _ _ _ _ _ _ _ _ _ _ _ _ T). replace (S u+k) with (u+S k) by lia. exact A.
Qed.
Lemma open_scales n : scales3 (third (level n)) (exitSize n-2).
Proof.
 destruct (lin3e201_apply.sizes n) as (T & E & _). pose proof (lin3e219_path.depth_formula n) as D.
 unfold scales3,third,exitSize,trainExit,qHigh,childP,upperP,Pnx,PK,level,lin3e197_dash.wide in *. lia.
Qed.
Definition stopsAt ka y (d:ldat) :=
 dP d=upperP ka /\
 lin3e526_stop.stops d [] (@frame true ka 3 (openRow ka y)) [] (balanceAt ka (17+8*3) (2+2*3)).
