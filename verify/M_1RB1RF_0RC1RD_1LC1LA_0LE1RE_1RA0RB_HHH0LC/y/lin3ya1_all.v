(* lin3ya1_all (stage lin3ya1, by hand): THE ONE LIST OF CHECKERS, and the conditional theorem over it.
   checkR: the product first (prodTW: stop x root x rows, with the root tests without inner edge), then the base's list freeR, which holds every branch the product does not have (the child among them).
   checkL: the product of the line (lineT), then the base's list freeL.
   TO ADD A CHECKER c: one sound_orR (or sound_orL) argument here, or none at all: levels_halt / levels_never take any extra sound pair as an argument.  No level, no step bound. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
From L3 Require Import lin3e221_loop lin3ex1_levels lin3ya0_width lin3ya0_free lin3ya0_cond lin3ya3_prod lin3ya3_line lin3ya1_cond lin3ya1_parts lin3ya1_gaps lin3ya1_wide.
From L3 Require lin3xs3_reg lin3xm9_wide lin3ya0_old.
Local Open Scope nat_scope.
Definition checkR : checkerR := fun w=>orR (@prodTW w) (@freeR w).
Definition checkL : checkerL := fun w=>orL (@lineT w) (@freeL w).
Theorem prod_soundR : soundR (@prodTW). Proof. intro w. exact (conj (@prodTW_reg w) (@prodTW_kid w)). Qed.
Theorem line_soundL : soundL (@lineT). Proof. intro w. exact (@lineT_line w). Qed.
Theorem checkR_sound : soundR checkR. Proof. exact (sound_orR _ _ prod_soundR base_soundR). Qed.
Theorem checkL_sound : soundL checkL. Proof. exact (sound_orL _ _ line_soundL base_soundL). Qed.
(* what is contained, for all tables *)
Theorem free_inR w n0 z t : @freeR w n0 z t=true -> checkR w n0 z t=true. Proof. exact (orR_keep (@prodTW w) _ n0 z t). Qed.
Theorem prod_inR w n0 z t : @prodT w n0 z t=true -> checkR w n0 z t=true. Proof. intro H. exact (orR_new (@prodTW w) _ n0 z t (prodTW_keep n0 z t H)). Qed.
Theorem free_inL w N t : @freeL w N t=true -> checkL w N t=true. Proof. exact (orL_keep (@lineT w) _ N t). Qed.
Theorem prod_inL w N t : @lineT w N t=true -> checkL w N t=true. Proof. exact (orL_new (@lineT w) _ N t). Qed.
Theorem old_inR n0 z t : lin3xs3_reg.allR9 n0 z t=true -> checkR w1024 n0 z t=true. Proof. intro H. exact (free_inR _ _ _ _ (lin3ya0_old.incl_allR9 _ _ _ H)). Qed.
Theorem old_inL N t : lin3xm9_wide.allL4 N t=true -> checkL w1024 N t=true. Proof. intro H. exact (free_inL _ _ _ (lin3ya0_old.incl_allL4 _ _ H)). Qed.
Theorem cover_base k : coverW k -> coverP checkR checkL k.
Proof. intro H. apply (cover_more baseR checkR baseL checkL k free_inR free_inL). exact H. Qed.
(* THE CONDITIONAL THEOREM OVER THE LIST *)
Theorem levels_never : (forall k,287<=k -> coverP checkR checkL k \/ stepAt k) -> ~halts tm c0.
Proof. exact (never_halts_if checkR checkL checkR_sound checkL_sound). Qed.
Theorem levels_halt P GR GW GK GH GL GT :
 (forall k,287<=k -> coverP checkR checkL k \/ stepAt k \/ owes P GR GW GK GH GL GT k) -> halts tm c0 -> exists k,287<=k /\ someGap GR GW GK GH GL GT k.
Proof. exact (halt_only_in_gap checkR checkL P GR GW GK GH GL GT checkR_sound checkL_sound). Qed.
(* the same with checkers that are not in the list yet *)
Theorem levels_halt_with R L P GR GW GK GH GL GT : soundR R -> soundL L ->
 (forall k,287<=k -> coverP (fun w=>orR (R w) (checkR w)) (fun w=>orL (L w) (checkL w)) k \/ stepAt k \/ owes P GR GW GK GH GL GT k) -> halts tm c0 -> exists k,287<=k /\ someGap GR GW GK GH GL GT k.
Proof. intros A B. exact (halt_only_in_gap _ _ P GR GW GK GH GL GT (sound_orR _ _ A checkR_sound) (sound_orL _ _ B checkL_sound)). Qed.
