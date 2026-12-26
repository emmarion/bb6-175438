From L3 Require lin3e20_zone lin3e223_place lin3e230_cost lin3e257_budget lin3e257_div lin3e257_measured lin3e30_carry lin3e34_tr lin3e38_fin lin3e504_class lin3e504_hist.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e30_carry.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e34_tr lin3e504_hist lin3e504_class lin3e223_place lin3e38_fin lin3e257_div lin3e257_budget lin3e257_measured lin3e230_cost.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope Z_scope.
Definition frame ka Q (v:fields) : lst :=
 let '(m,G,a,b):=v in (writes ka Q m,G,a,b).
Definition line ka Q v z := lvOf (upperP ka) (frame ka Q v)::z.
Definition fundsAt ka Q v := lin3e34_tr.GI (upperP ka) (M2K ka) (frame ka Q v).
Definition advance ka Q v := localNext (lowD ka 3) (due ka Q) v.
Definition emit P x g gf z z' :=
 AscV (Pnx P) (token P x g) (thirdGap P gf-bill P x g/15) z (Z.to_N (token P x g)) z'.
