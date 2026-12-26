(* lin3ya4_stops2, by hand (stage lin3ya4): THE WIDER LIST OF THE CHILD'S STOPS, allS2 = allS and the fourth merge's shorter child (lin3ya5_test.quad_kid_ok, test quadT on the level alone, all three kinds of root).
   The list allS of the finished record is unchanged; all_wider : what allS accepts allS2 accepts.  No level, no step bound. *)
From Coq Require Import Arith List ZArith Lia.
From L3 Require Import lin3e221_loop lin3xs4_reg lin3ya0_free lin3ya4_prod lin3ya4_stops.
From L3 Require lin3ya0_width lin3ya4_prop lin3ya5_test lin3e699_guard.
Local Open Scope nat_scope.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Definition quadK : kidStop := fun n0 fi s Q => lin3ya5_test.quadT (level (S n0)) Q.
Theorem quadK_sound : kidStopSound quadK.
Proof.
 intros n0 z fi k Kz K4 Z1 Pk Cq Big s Q H. destruct (lin3ya5_test.quad_kid_ok (S n0) z Q Kz K4 Pk H) as (_ & S). do 2 eexists. exact (lin3ya4_prop.stop_all _ _ _ _ S).
Qed.
Definition allS2 : kidStop := orK allS quadK.
Theorem all_sound2 : kidStopSound allS2. Proof. exact (orK_sound _ _ all_sound quadK_sound). Qed.
Theorem all_wider n0 fi s Q : allS n0 fi s Q=true -> allS2 n0 fi s Q=true. Proof. exact (orK_new _ _ _ _ _ _). Qed.
Theorem kidAny_wider n0 z t : kidAny allS n0 z t=true -> kidAny allS2 n0 z t=true. Proof. exact (kidAny_keep allS allS2 n0 z t (all_wider n0)). Qed.
End WidthS.
