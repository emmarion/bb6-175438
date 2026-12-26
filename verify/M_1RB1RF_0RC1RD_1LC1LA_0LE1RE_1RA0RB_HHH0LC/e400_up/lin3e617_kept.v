From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e536_flow lin3e41_tow lin3e42_fast lin3e537_cross lin3e565_seed lin3e570_slots lin3e570_ready lin3e583_pass lin3e583_chain lin3e261_birth lin3e614_seed lin3e614_route lin3e614_tower lin3e617_path.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition kept dep P f h z :=
 exists ds C g u, length ds=S dep /\ clockAt ds 1=h /\ due ds 1 /\
   RegA (dP C) /\ loneAdmission C (g 0) /\ seedRoom C u /\ ~narrowSeed (dP C) u /\
   callers ds P f z (dP C) g 1 (merged (dP C) (g 0) u).
Theorem keep_rows v dep P f h z :
 canGrow v dep P f h z ->
 exists w,kept dep P f (h+duration dep) w /\
 forall a p,routeActions P f h (duration dep) a p z a p w.
Proof.
 intro H. induction H as [d r g z R E F A L Y T|i d r h z t R B T U IH].
 - destruct (wide_route d r v g z false 0 R E F A L Y T) as (M & N & w & Run & O).
   exists w. split;[|intros a p;exact (relabel _ _ _ _ _ _ _ _ _ _ _ Run)].
   exists [(d,r)],g,(childClock d r),(sentAt d r 5 (N.of_nat v)).
   split;[reflexivity|]. split;[reflexivity|]. split;[exact (conj L I)|].
   split;[exact F|]. split;[exact A|]. split;[exact M|]. split;[rewrite E;exact N|].
   rewrite E. exact (oneCaller d r [] w _ _ _ 1 _ R O (noCaller _ _ _ _)).
 - destruct IH as (w & (ds & C & g & u & Len & Date & Money & F & Adm & M & N & Path) & Run).
   destruct (route_chain d r h (duration i) z t false 0 false 0 w R B T (Run false 0))
      as (s & A & O).
   exists s. split;[|intros a p;exact (relabel _ _ _ _ _ _ _ _ _ _ _ A)].
   exists ((d,r)::ds),C,g,u. split;[cbn [length];rewrite Len;reflexivity|].
   split;[cbn [clockAt duration];rewrite Date;unfold thirdDate;lia|].
   split;[split;[rewrite Date;exact B|exact Money]|].
   split;[exact F|]. split;[exact Adm|]. split;[exact M|]. split;[exact N|].
   apply (oneCaller d r ds s w _ _ _ _ R);[rewrite Date;exact O|exact Path].
Qed.
